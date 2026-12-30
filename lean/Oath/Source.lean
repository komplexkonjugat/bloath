import Oath.Source.Grouping
import Oath.Source.Closure
import Oath.Source.Scalar.Refinement
import Oath.Source.Control.Refinement
import Oath.Source.Numeric.Refinement
import Oath.Source.Aggregate.Refinement
import Oath.Source.Compose

/- Independent, bounded Blood source reader for the supported fragment.
   `Oath.Source.parse` takes the original file bytes. A successful parse
   establishes syntax only. Resolution, typing and lowering are separate. -/
