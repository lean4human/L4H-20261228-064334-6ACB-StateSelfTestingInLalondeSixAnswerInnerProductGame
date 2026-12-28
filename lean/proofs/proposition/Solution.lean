import Target
import GameFrames
import Compressed

open LalondeSix

theorem wishpool_solution : wishpool_target_prop := by
  intro m n hm hn ψ hunit _ hgame
  obtain ⟨_, _, L, K, S, hL, hK, hX⟩ := exists_strategy_core (Matrix.of ψ) hgame
  exact S.extract_on_core hm hn (Matrix.of ψ) hunit L K hL hK hX
