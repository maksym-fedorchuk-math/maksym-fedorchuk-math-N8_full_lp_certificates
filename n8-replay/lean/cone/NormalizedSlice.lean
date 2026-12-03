import ExtremeRay
import Separator

/-! Existence of an extremal minimizer on the q=1 slice used in the submitted proof.
Fourier–Motzkin supplies attainment over any ordered field. -/
namespace Overnight.Cone
variable {K H : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

private def sliceRows (L : H → Fin n → K) (q D : Fin n → K) :
    (Fin n ⊕ (H ⊕ H)) ⊕ (Unit ⊕ (Unit ⊕ Unit)) → Polyhedron.Row K n
  | .inl (.inl i) => ⟨0,0,fun j => if i=j then -1 else 0⟩
  | .inl (.inr (.inl h)) => ⟨0,0,L h⟩
  | .inl (.inr (.inr h)) => ⟨0,0,fun i => -L h i⟩
  | .inr (.inl ()) => ⟨-1,0,q⟩
  | .inr (.inr (.inl ())) => ⟨1,0,fun i => -q i⟩
  | .inr (.inr (.inr ())) => ⟨0,1,D⟩

private theorem slice_iff (L : H → Fin n → K) (q D : Fin n → K) (t : K) :
    Polyhedron.imp (sliceRows L q D) t ↔
    ∃ x, design L x ∧ dot q x=1 ∧ t ≤ -dot D x := by
  constructor
  · rintro ⟨x,v⟩
    have q1 := v (.inr (.inl ())); have q2 := v (.inr (.inr (.inl ())))
    have best := v (.inr (.inr (.inr ())))
    simp [sliceRows,Polyhedron.Row.eval] at q1 q2 best
    refine ⟨x,⟨fun i => ?_,fun h => ?_⟩,?_,?_⟩
    · simpa [sliceRows,Polyhedron.Row.eval,ite_mul] using v (.inl (.inl i))
    · have l := v (.inl (.inr (.inl h))); have r := v (.inl (.inr (.inr h)))
      simp [sliceRows,Polyhedron.Row.eval] at l r; exact le_antisymm l r
    · unfold dot; linarith
    · unfold dot; linarith
  · rintro ⟨x,nn,eq,bound⟩
    refine ⟨x,fun row => ?_⟩
    rcases row with (i|j)
    · rcases i with i|h
      · simpa [sliceRows,Polyhedron.Row.eval,ite_mul] using nn.1 i
      · rcases h with h|h <;> have a := nn.2 h <;> unfold dot at a <;>
          simp [sliceRows,Polyhedron.Row.eval,a]
    · rcases j with ⟨⟩|j
      · unfold dot at eq; simp [sliceRows,Polyhedron.Row.eval,eq]
      · rcases j with ⟨⟩|⟨⟩
        · unfold dot at eq; simp [sliceRows,Polyhedron.Row.eval,eq]
        · unfold dot at bound; simp [sliceRows,Polyhedron.Row.eval]; linarith

private theorem dot_pos {q x : Fin n → K} (qpos : ∀ i, 0<q i)
    (xp : positiveOrthant x) (nz : x≠0) : 0 < dot q x := by
  have p : ∃ i, 0<x i := by
    by_contra! h; exact nz (funext fun i => le_antisymm (h i) (xp i))
  obtain ⟨i,hi⟩ := p
  exact Finset.sum_pos' (fun k _ => mul_nonneg (qpos k).le (xp k))
    ⟨i,Finset.mem_univ _,mul_pos (qpos i) hi⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem dot_scale (D x : Fin n → K) (t : K) :
    dot D (fun i => t*x i) = t*dot D x := by
  simp only [dot,Finset.mul_sum]
  apply Finset.sum_congr rfl; intros; ring

private theorem scale_design (L : H → Fin n → K) (x : Fin n → K)
    (hx : design L x) (t : K) (ht : 0≤t) : design L (fun i => t*x i) :=
  ⟨fun i => mul_nonneg ht (hx.1 i),fun h => by rw [dot_scale,hx.2 h,mul_zero]⟩

/-- Coordinate bound for the positive slice. Over the reals the slice is also
closed, being defined by finitely many linear equalities and weak inequalities. -/
theorem slice_coordinate_bound (L : H → Fin n → K) (q u : Fin n → K)
    (qpos : ∀ i, 0<q i) (hu : design L u) (unit : dot q u=1) (i : Fin n) :
    0 ≤ u i ∧ u i ≤ 1/q i := by
  refine ⟨hu.1 i,(le_div_iff₀ (qpos i)).2 ?_⟩
  rw [mul_comm,←unit]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (qpos j).le (hu.1 j)) (Finset.mem_univ i)

/-- Minimum on a nonempty positive slice; the returned lower bound applies to the
entire (unscaled) cone. -/
theorem slice_minimum [Fintype H] (L : H → Fin n → K) (q D x : Fin n → K)
    (qpos : ∀ i, 0<q i) (hx : design L x) (nz : x≠0) :
    ∃ a, design L a ∧ dot q a=1 ∧ ∀ u, design L u → dot D a*dot q u ≤ dot D u := by
  classical
  have qx := dot_pos qpos hx.1 nz
  let y := fun i => (dot q x)⁻¹*x i
  have hy := scale_design L x hx _ (inv_pos.mpr qx).le
  have yn : dot q y=1 := by rw [show dot q y = (dot q x)⁻¹*dot q x from dot_scale _ _ _,inv_mul_cancel₀ qx.ne']
  have nonempty : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra! h; apply nz; funext i; exfalso; exact h ⟨i,Finset.mem_univ _⟩
  obtain ⟨i,_,small⟩ := Finset.univ.exists_min_image (fun i => D i/q i) nonempty
  let r := D i/q i
  have lin (u : Fin n → K) (nn : positiveOrthant u) : r*dot q u ≤ dot D u := by
    simp only [dot,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (qpos k)).mp (small k (Finset.mem_univ k))) (nn k)
  have start := (slice_iff L q D (-dot D y)).2 ⟨y,hy,yn,le_rfl⟩
  have bound (t) (ht : Polyhedron.imp (sliceRows L q D) t) : t ≤ -r := by
    obtain ⟨z,hz,zq,g⟩ := (slice_iff _ _ _ _).1 ht
    have l := lin z hz.1; rw [zq,mul_one] at l; linarith
  obtain ⟨s,feas,best⟩ := Polyhedron.finite_lp_attains (sliceRows L q D) ⟨_,start⟩ ⟨_,bound⟩
  obtain ⟨a,adm,an,sa⟩ := (slice_iff _ _ _ _).1 feas
  refine ⟨a,adm,an,fun u hu => ?_⟩
  by_cases uz : u=0
  · simp [uz,dot]
  · have qu := dot_pos qpos hu.1 uz
    let v := fun i => (dot q u)⁻¹ * u i
    have hv := scale_design L u hu _ (inv_pos.mpr qu).le
    have vn : dot q v=1 := (dot_scale _ _ _).trans (inv_mul_cancel₀ qu.ne')
    have opt := best _ ((slice_iff _ _ _ _).2 ⟨v,hv,vn,le_rfl⟩)
    have hu' : dot D a ≤ (dot q u)⁻¹*dot D u := by
      have e : dot D v = (dot q u)⁻¹*dot D u := dot_scale _ _ _
      linarith
    exact (le_div_iff₀ qu).mp (by simpa [div_eq_mul_inv,mul_comm] using hu')

/-- The positive slice contains a minimizer which spans an extremal ray of the
original cone. Its displayed bound also holds away from the normalized slice. -/
theorem extremal_minimizer [Fintype H] (L : H → Fin n → K) (q D x : Fin n → K)
    (qpos : ∀ i, 0<q i) (hx : design L x) (nz : x≠0) :
    ∃ b, extremalGenerator L b ∧ dot q b=1 ∧
      ∀ u, design L u → dot D b * dot q u ≤ dot D u := by
  obtain ⟨a,ha,an,best⟩ := slice_minimum L q D x qpos hx nz
  let r := dot D a
  let Z := fun i => D i - r*q i
  let face : H ⊕ Unit → Fin n → K := Sum.elim L (fun _ => Z)
  have gap (u : Fin n → K) : dot Z u = dot D u - r*dot q u := by
    simp only [Z,dot,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  have onFace (u : Fin n → K) : design face u ↔ design L u ∧ dot Z u=0 := by
    constructor
    · intro h; exact ⟨⟨h.1,fun h' => h.2 (.inl h')⟩,h.2 (.inr ())⟩
    · rintro ⟨uL,uz⟩; refine ⟨uL.1,fun h => ?_⟩
      rcases h with h|⟨⟩
      · exact uL.2 h
      · exact uz
  have af := (onFace a).2 ⟨ha,by rw [gap,an,mul_one]; exact sub_self _⟩
  have az : a≠0 := by intro h; simp [h,dot] at an
  obtain ⟨b,hb,bn,_,least⟩ := minimal_subdesign face af az
  have qb := dot_pos qpos hb.1 bn
  let t := (dot q b)⁻¹
  have tp : 0 < t := inv_pos.mpr qb
  let c := fun i => t*b i
  have cf := scale_design face b hb t tp.le
  have cn : dot q c=1 := (dot_scale _ _ _).trans (inv_mul_cancel₀ qb.ne')
  have cz : c≠0 := by intro h; simp [h,dot] at cn
  have sc : support c = support b := by
    ext i; simp only [mem_support,c,mul_pos_iff_of_pos_left tp]
  have cm : minimalSupport face c := by
    intro S h; exact least _ (sc ▸ h)
  have extreme := minimal_is_extreme face c cf cz cm
  obtain ⟨cl,czero⟩ := (onFace c).1 cf
  have extremal : extremalGenerator L c := by
    refine ⟨cl,cz,fun u v hu hv eq => ?_⟩
    have plus : dot Z u + dot Z v = dot Z c := by
      simp only [dot,← Finset.sum_add_distrib,← mul_add,eq]
    have up : 0 ≤ dot Z u := by rw [gap]; exact sub_nonneg.mpr (best _ hu)
    have vp : 0 ≤ dot Z v := by rw [gap]; exact sub_nonneg.mpr (best _ hv)
    exact extreme.2.2 u v ((onFace u).2 ⟨hu,by linarith⟩) ((onFace v).2 ⟨hv,by linarith⟩) eq
  have dc : dot D c = r := by rw [gap,cn,mul_one] at czero; exact sub_eq_zero.mp czero
  exact ⟨c,extremal,cn,fun u h => by rw [dc]; exact best u h⟩

/-- The submitted proof itself. The separator is nonnegative on every F-curve, the
selected extremal generator minimizes it on the q=1 slice, and its support is noncritical. -/
theorem manuscript_ray [Fintype H] {m : ℕ} (L : H → Fin n → K) (A : Fin n → Fin m → K)
    (q : Fin n → K) (qpos : ∀ i, 0<q i) (normalized : ∀ j, (∑ i, q i*A i j)=1)
    (columns : ∀ h j, (∑ i, L h i*A i j)=0)
    (outside : ∃ x : Fin n → K, design L x ∧ ¬generated A x) :
    ∃ D b, (∀ j, 0≤ ∑ i, D i*A i j) ∧ dot D b<0 ∧ extremalGenerator L b ∧ dot q b=1 ∧
      (∀ u, design L u → dot D b*dot q u ≤ dot D u) ∧
      ¬generated A b ∧ ¬critical A (support b) := by
  obtain ⟨x,hx,hout⟩ := outside
  obtain ⟨D,negative,dual⟩ := separator_of_outside A x hout
  have nx : x≠0 := by intro eq; simp [eq,dot] at negative
  have qx := dot_pos qpos hx.1 nx
  obtain ⟨b,extreme,bq,best⟩ := extremal_minimizer L q D x qpos hx nx
  have bd : dot D b<0 := by
    by_contra! ge
    linarith [mul_nonneg ge qx.le,best x hx]
  have nonneg (w : Fin m → K) (hw : positiveOrthant w) : 0 ≤ dot D (combination A w) := by
    rw [dot_combination]; exact Finset.sum_nonneg (fun j _ => mul_nonneg (dual j) (hw j))
  refine ⟨D,b,dual,bd,extreme,bq,best,?_,?_⟩
  · rintro ⟨w,hw,eq⟩
    exact (not_le_of_gt bd) (eq ▸ nonneg w hw)
  · rintro ⟨w,hw,nz,off⟩
    let v := combination A w
    have pv : ∃ j, 0<w j := by
      by_contra! h
      have wz : w=0 := funext fun j => le_antisymm (h j) (hw j)
      apply nz; rw [wz]; funext i; simp [combination]
    obtain ⟨j,hj⟩ := pv
    have qv : 0 < dot q v := by
      change 0 < dot q (combination A w)
      simp only [dot_combination,normalized,one_mul]
      exact Finset.sum_pos' (fun _ _ => hw _) ⟨j,Finset.mem_univ _,hj⟩
    obtain ⟨e,ep,small⟩ := small_step extreme.1.1 off
    let u := fun i => b i-e*v i
    have hu : design L u := by
      refine ⟨fun i => sub_nonneg.mpr (small i),fun h => ?_⟩
      simp [u,v,dot_sub_smul,dot_combination,columns,extreme.1.2 h]
    have lower := best u hu
    simp only [u,dot_sub_smul,bq,mul_sub,mul_one] at lower
    have neg := mul_neg_of_neg_of_pos bd (mul_pos ep qv)
    have pos := mul_nonneg ep.le (nonneg w hw)
    change 0 ≤ e*dot D v at pos
    linarith

#print axioms slice_minimum
#print axioms extremal_minimizer
#print axioms manuscript_ray
end Overnight.Cone
