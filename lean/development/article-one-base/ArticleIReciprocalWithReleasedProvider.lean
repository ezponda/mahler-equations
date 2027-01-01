import Statements.EffectiveSubspaceProved
import ReciprocalSubspaceEndpoint

/-! Linking the published effective Subspace Theorem to the exact
reciprocal target. This separate module requires the upstream proof. -/
namespace ArticleI.Manuscript

private theorem releasedSubspaceInput : PublishedEffectiveSubspaceTheorem := by
  change EffectiveSubspace.Statement
  exact w546447.w765667

theorem reciprocalWithReleasedProvider : ArticleI.Reciprocal :=
  reciprocalOfPublishedSubspace releasedSubspaceInput

end ArticleI.Manuscript
