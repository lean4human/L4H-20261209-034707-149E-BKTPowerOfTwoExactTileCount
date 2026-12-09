-- trureturing-ref: 150fa8326d7ceb83d193426db10090878718f520
import Target
import D5.S3.Combinatorics.IntegerTilings.ExactCutoffCount

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  exact BKT.exact_cutoff_count n
