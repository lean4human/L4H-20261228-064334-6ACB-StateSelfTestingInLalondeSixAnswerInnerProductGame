import Coordinates
import FrameTransfer

open Matrix
open scoped ComplexOrder
namespace LalondeSix
noncomputable section

def highLabel (i : Fin 4) : Fin 6 := i.castLE (by decide)
theorem highLabel_inj : Function.Injective highLabel := by
  intro i j h
  exact Fin.ext (congrArg (fun x : Fin 6 => x.val) h)

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  (S : Strategy (A := A) (B := B))

def Strategy.frameA (i : Fin 4) := S.projA (highLabel i)
def Strategy.frameB (i : Fin 4) := S.right 0 (highLabel i)

theorem Strategy.frame_match (i : Fin 4) :
    S.frameA i * S.state = S.state * S.frameB i :=
  (S.coordinates (highLabel i)).1

theorem Strategy.build_frame {r s : Matrix A A ℂ}
    (hr : r.IsHermitian) (hs : s.IsHermitian)
    (rr : r * r = ∑ i, S.frameA i) (ss : s * s = ∑ i, S.frameA i)
    (comm : r * s = s * r)
    (rx : ∀ i, r * S.frameA i = S.frameA (flipFirst i) * r)
    (sx : ∀ i, s * S.frameA i = S.frameA (flipSecond i) * s) :
    HighFrame S.frameA r s :=
  ⟨fun i => (S.coordinates (highLabel i)).2.1, fun i => (S.coordinates (highLabel i)).2.2.1,
    fun _ _ h => S.left_orthogonal _ _ (highLabel_inj.ne h), hr,hs,rr,ss,comm,rx,sx⟩

theorem Strategy.transfer_frame {r s : Matrix A A ℂ} {u v : Matrix B B ℂ}
    (ha : HighFrame S.frameA r s) (mu : S.matching r u) (mv : S.matching s v)
    (hu : u.IsHermitian) (hv : v.IsHermitian) : HighFrame S.frameB u v :=
  ha.transfer S.state S.faithfulRight S.frame_match mu mv
    (fun i => (S.right_pos 0 (highLabel i)).isHermitian) hu hv

theorem Strategy.frame_block {r s : Matrix A A ℂ} {u v : Matrix B B ℂ}
    (hb : HighFrame S.frameB u v) (mu : S.matching r u) (mv : S.matching s v)
    (i j : Fin 4) :
    highRow S.frameA r s i * S.state * (highRow S.frameB u v j)ᴴ =
      if i = j then S.projA 0 * S.state else 0 :=
  high_block S.state hb (S.frame_match 0) mu mv i j

end
end LalondeSix
