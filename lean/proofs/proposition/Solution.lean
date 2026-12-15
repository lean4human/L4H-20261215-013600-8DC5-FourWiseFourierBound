import Target
import FourWiseFourier.Bound

theorem wishpool_solution : wishpool_target_prop :=
  fun _ hn _ hF hu => FourWiseFourier.degree_bound hn hF hu
