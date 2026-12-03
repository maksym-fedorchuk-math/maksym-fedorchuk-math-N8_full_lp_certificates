import SupportRelabel
import N8Geometry

/-! The exact geometric row order and the actual signed F-curve matrix of the
archive. Every marking transposition transports its four branches as sets, then
permutes the 119 intersection coordinates. Arbitrary permutations and cone
witnesses are handled symbolically. -/
namespace N8Audit.PartitionRelabel
open Overnight.N8Geometry
open scoped BigOperators

/-- Canonical four-block key to its index in the job's curve order. -/
def curveInverse : Std.HashMap Nat Nat := Id.run do
  let mut tab : Std.HashMap Nat Nat := {}
  for (p,n) in parts.toList.zipIdx do tab := tab.insert (partitionKey p) n
  return tab

def curveSwapTables : Array (Array Nat) := Id.run do
  let mut tab := #[]
  for i in List.finRange 8 do
    for j in List.finRange 8 do
      tab := tab.push (parts.map (fun p =>
        curveInverse.getD (partitionKey (p.map (swapMask i j))) 1701))
  return tab

def swapF (i j : Mark) (f : Curve) : Curve :=
  ⟨(curveSwapTables[i.val*8+j.val]!)[f.val]! % 1701, Nat.mod_lt _ (by decide)⟩

theorem geometry_curve_involution : ∀ i j : Mark, ∀ f : Curve, swapF i j (swapF i j f) = f := by
  native_decide

/-- This aggregate records the defining four-branch key, defending against a
lookup default or an accidental permutation of signed rows of equal shape. -/
theorem geometry_curve_parts : ∀ i j : Mark, ∀ f : Curve,
    partitionKey (parts[(swapF i j f).val]!) =
      partitionKey (parts[f.val]!.map (swapMask i j)) := by
  native_decide

theorem geometry_curve_intersection : ∀ i j : Mark, ∀ f : Curve, ∀ d : Label,
    matrixZ (swapD i j d) (swapF i j f) = matrixZ d f := by native_decide

structure FRelabel (σ : Equiv.Perm Mark) extends Relabel σ where
  curves : Equiv.Perm Curve
  matrix_eq : ∀ d f, matrixZ (labels d) (curves f) = matrixZ d f

def Fid : FRelabel (Equiv.refl Mark) :=
  ⟨identity,Equiv.refl Curve,fun _ _ => rfl⟩

def Fthen {σ τ} (l : FRelabel σ) (r : FRelabel τ) : FRelabel (σ.trans τ) :=
  ⟨thenRelabel l.toRelabel r.toRelabel,l.curves.trans r.curves,
    fun d f => (r.matrix_eq (l.labels d) (l.curves f)).trans (l.matrix_eq d f)⟩

def Fswap (i j : Mark) : FRelabel (Equiv.swap i j) :=
  ⟨swapRelabel i j,
    ⟨swapF i j,swapF i j,geometry_curve_involution i j,geometry_curve_involution i j⟩,
    fun d f => geometry_curve_intersection i j f d⟩

theorem exists_Frelabel (σ : Equiv.Perm Mark) : Nonempty (FRelabel σ) :=
  generated (fun τ => Nonempty (FRelabel τ)) ⟨Fid⟩
    (fun _ i j ⟨r⟩ => ⟨Fthen r (Fswap i j)⟩) Finset.univ.toList σ (by simp)

def Finverse {σ} (L : FRelabel σ) : FRelabel σ.symm :=
  ⟨inverse L.toRelabel, L.curves.symm,fun d f => by
    simpa using (L.matrix_eq (L.labels.symm d) (L.curves.symm f)).symm⟩

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem push_combination {σ} (L : FRelabel σ) (w : Curve → R) (d : Label) :
    Overnight.Cone.combination (matrix R) (fun j => w (L.curves.symm j)) (L.labels d) =
      Overnight.Cone.combination (matrix R) w d := by
  unfold Overnight.Cone.combination
  rw [← Equiv.sum_comp L.curves (fun j : Curve => matrix R (L.labels d) j * w (L.curves.symm j))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Equiv.symm_apply_apply,matrix,L.matrix_eq]

omit [IsStrictOrderedRing R] in
theorem critical_transfer {σ} (L : FRelabel σ) {C D : Finset Label}
    (maps : ∀ d ∈ C, L.labels d ∈ D) (h : Overnight.Cone.critical (matrix R) C) :
    Overnight.Cone.critical (matrix R) D := by
  obtain ⟨w,hw,hn,off⟩ := h
  let w' : Curve → R := fun j => w (L.curves.symm j)
  refine ⟨w',fun j => hw (L.curves.symm j),?_,?_⟩
  · intro zero
    apply hn
    funext d
    calc Overnight.Cone.combination (matrix R) w d =
          Overnight.Cone.combination (matrix R) w' (L.labels d) := (push_combination L w d).symm
      _ = 0 := congrFun zero (L.labels d)
  · intro e he
    obtain ⟨d,rfl⟩ := L.labels.surjective e
    exact (push_combination L w d).symm ▸ off d (fun hd => he (maps d hd))

omit [IsStrictOrderedRing R] in
theorem critical_map_iff {σ} (L : FRelabel σ) (C : Finset Label) :
    Overnight.Cone.critical (matrix R) (C.map L.labels.toEmbedding) ↔
      Overnight.Cone.critical (matrix R) C := by
  constructor
  · exact critical_transfer (Finverse L) (fun _ h => Finset.mem_map_equiv.mp h)
  · exact critical_transfer L (fun d h => Finset.mem_map.mpr ⟨d,h,rfl⟩)

#print axioms exists_Frelabel
#print axioms critical_map_iff
end N8Audit.PartitionRelabel
