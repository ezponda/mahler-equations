import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseLink
import ArticleOne.I4Dispersa
namespace I4Base

theorem ofDispersa [ExternalInput.Evertse] (h : I4Dispersa.PureTarget) : I4Base.TheoremA :=
  ofPure fun T ht x hx J _ g p => h T ht x hx J g (fun j => (p j).2)

end I4Base
