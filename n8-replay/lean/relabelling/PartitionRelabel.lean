import FrontierSemantics

/-! Equivariance for the actual 119 partition labels and the pair tables at eight
markings. We verify the action of marking transpositions by finite evaluation,
then prove that they generate all marking permutations. -/
namespace N8Audit
namespace PartitionRelabel

def blockMask (s : List Nat) := s.foldl (fun (a : Nat) i => a ||| (2^i)) 0

def masks := sideList.map blockMask
def pairMasks := pairLists.map (fun list => list.map blockMask)

def splitInverse : Array Nat := Id.run do
  let mut tab := Array.replicate 256 119
  for i in [:119] do
    let m := masks[i]!
    tab := (tab.set! m i).set! (255-m) i
  return tab

def pairInverse : Array (Array Nat) := pairMasks.map fun row => Id.run do
  let mut tab := Array.replicate 256 21
  for p in [:21] do tab := tab.set! row[p]! p
  return tab

def swapMask (i j : Mark) (m : Nat) :=
  if m.testBit i.val == m.testBit j.val then m else m ^^^ (2^i.val) ^^^ (2^j.val)

def swapD (i j : Mark) (d : Label) : Label :=
  ⟨splitInverse[swapMask i j masks[d.val]!]! % 119, Nat.mod_lt _ (by decide)⟩

def swapP (i j t : Mark) (p : PairAtMark) : PairAtMark :=
  let t' := Equiv.swap i j t
  let m := swapMask i j (pairMasks[t.val]!)[p.val]!
  ⟨(pairInverse[t'.val]!)[m]! % 21, Nat.mod_lt _ (by decide)⟩

def separated (d : Label) (u v : Mark) : Bool :=
  masks[d.val]!.testBit u.val != masks[d.val]!.testBit v.val

theorem geometry_invol :
    (∀ i j : Mark, ∀ d : Label, swapD i j (swapD i j d) = d) ∧
    (∀ i j t : Mark, ∀ p : PairAtMark,
        swapP i j (Equiv.swap i j t) (swapP i j t p) = p) := by native_decide

theorem geometry_swap_sep : ∀ i j : Mark, ∀ d : Label, ∀ u v : Mark,
    separated (swapD i j d) (Equiv.swap i j u) (Equiv.swap i j v) = separated d u v := by
  native_decide

theorem geometry_swap_hits : ∀ i j t : Mark, ∀ d : Label, ∀ p : PairAtMark,
    hits (swapD i j d).val (Equiv.swap i j t).val (swapP i j t p).val =
      hits d.val t.val p.val := by native_decide

theorem cut_ext : ∀ d e : Label, (∀ x y : Mark, separated d x y = separated e x y) → d=e := by
  native_decide

structure Relabel (σ : Equiv.Perm Mark) where
  labels : Equiv.Perm Label
  pairs : Mark → Equiv.Perm PairAtMark
  sep_eq : ∀ d x y, separated (labels d) (σ x) (σ y) = separated d x y
  hits_eq : ∀ d t p, hits (labels d).val (σ t).val (pairs t p).val = hits d.val t.val p.val

def identity : Relabel (Equiv.refl Mark) :=
  ⟨Equiv.refl Label, fun _ => Equiv.refl PairAtMark, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

def thenRelabel {σ τ} (L : Relabel σ) (T : Relabel τ) : Relabel (σ.trans τ) where
  labels := L.labels.trans T.labels
  pairs := fun t => (L.pairs t).trans (T.pairs (σ t))
  sep_eq := fun d x y => (T.sep_eq (L.labels d) (σ x) (σ y)).trans (L.sep_eq d x y)
  hits_eq := fun d t p => (T.hits_eq (L.labels d) (σ t) (L.pairs t p)).trans (L.hits_eq d t p)

def swapRelabel (i j : Mark) : Relabel (Equiv.swap i j) where
  labels := ⟨swapD i j, swapD i j, geometry_invol.1 i j, geometry_invol.1 i j⟩
  pairs := fun t =>
    ⟨swapP i j t, swapP i j (Equiv.swap i j t), geometry_invol.2 i j t,
      fun p => by simpa using geometry_invol.2 i j (Equiv.swap i j t) p⟩
  sep_eq := geometry_swap_sep i j
  hits_eq := fun d t p => geometry_swap_hits i j t d p

/-- Eliminate one possibly moved marking at each induction step. -/
theorem generated (A : Equiv.Perm Mark → Prop) (one : A (Equiv.refl Mark))
    (step : ∀ τ i j, A τ → A (τ.trans (Equiv.swap i j)))
    (xs : List Mark) (σ : Equiv.Perm Mark)
    (h : ∀ y, σ y ≠ y → y ∈ xs) : A σ := by
  induction xs generalizing σ with
  | nil =>
    have he : σ = Equiv.refl Mark := by
      apply Equiv.ext
      intro y
      change σ y = y
      by_contra hn
      exact List.not_mem_nil (h y hn)
    subst σ
    exact one
  | cons x xs ih =>
    let s := Equiv.swap x (σ x)
    let τ := σ.trans s
    have small (y : Mark) (hy : τ y ≠ y) : y ∈ xs := by
      have hn : y ≠ x := by
        intro eq
        subst y
        exact hy (by simp [τ,s])
      have hn' : σ y ≠ y := by
        intro e
        have hm : y ≠ σ x := fun h' => hn (σ.injective (e.trans h'))
        exact hy (by simp [τ,s,e,Equiv.swap_apply_of_ne_of_ne hn hm])
      exact (List.mem_cons.mp (h y hn')).resolve_left hn
    have T := ih τ small
    have back : τ.trans s = σ := by ext y; simp [τ,s]
    exact back ▸ step τ x (σ x) T

theorem exists_relabel (σ : Equiv.Perm Mark) : Nonempty (Relabel σ) :=
  generated (fun τ => Nonempty (Relabel τ)) ⟨identity⟩
    (fun _ i j ⟨r⟩ => ⟨thenRelabel r (swapRelabel i j)⟩) Finset.univ.toList σ (by simp)

/-- The label action is uniquely characterized by transport of the actual
unordered cut. Thus any other implementation with this property agrees. -/
theorem label_unique {σ : Equiv.Perm Mark} (L : Relabel σ) (d e : Label)
    (h : ∀ x y, separated e (σ x) (σ y) = separated d x y) : e = L.labels d := by
  apply cut_ext
  intro x y
  obtain ⟨x,rfl⟩ := σ.surjective x
  obtain ⟨y,rfl⟩ := σ.surjective y
  exact (h x y).trans (L.sep_eq d x y).symm

#print axioms exists_relabel
end PartitionRelabel
end N8Audit
