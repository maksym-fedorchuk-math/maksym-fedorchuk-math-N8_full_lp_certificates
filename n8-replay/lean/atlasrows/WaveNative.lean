import GradeCore
import FacetKernel
namespace Overnight.AtlasRows.WaveNative

structure Address where
  page : GradePage
  base : Nat
  actBase : Nat

@[inline] def threshold (death : Nat) := if death=0 then 255 else death

@[inline] def mkAddress (pages : Array GradePage) (q perm : Nat) : Address :=
  let page := pages[q/400000]!
  ⟨page,denseRow page (q%400000),119*perm⟩

@[inline] def tag (page : GradePage) (r d : Nat) : Nat :=
  if r==0 then 0 else gradeCode (digit page.grid (119*(r-1)+d))

@[inline] def value (act : ByteArray) (s : Address) (d : Nat) :=
  tag s.page s.base (act[s.actBase+d]!.toNat%119)

@[inline] def blocked (act : ByteArray) (w d : Nat) (s : Address) : Bool :=
  let v := value act s d
  v==254 || v<w

@[noinline] def one (a : ByteArray) (prior now : Array GradePage)
    (front charts : Array ByteArray) (k i : Nat) : Bool :=
  let b := i/400000
  let j := i%400000
  let cur := now[b]!
  let ix := denseRow cur j
  let raw := digit cur.deaths j
  let w := threshold raw
  let cb := charts[b]!
  let addrs := (List.range k).map fun t =>
    mkAddress prior (FacetKernel.rowIndex cb (j*k+t)) (FacetKernel.permIndex cb (j*k+t))
  let ds := FacetKernel.localRow front[b]! k j
  (raw < 128) && FacetKernel.allRows (fun d =>
    let ct := tag cur ix d
    (ct==254 || (if raw=0 then 0<ct else (digit cur.extras (20*j+d/6)).testBit (d%6))) ||
      addrs.any (blocked a w d) || ds.contains d) 119

def segment (a : ByteArray) (prior now : Array GradePage)
    (front charts : Array ByteArray) (k start n : Nat) : Bool :=
  FacetKernel.allRows (fun i => one a prior now front charts k (start+i)) n
end Overnight.AtlasRows.WaveNative
