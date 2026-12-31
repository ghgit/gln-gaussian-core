import GaussianModel.RationalPoints.Main
import GaussianModel.Foundations.RiemannHypothesisAndCodes
import GaussianModel.Foundations.CategoriesAndStructures.Main
import GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.Main
import Results.AllFields.Covers.ExistenceOfData

theorem Core.riemann : _root_.RiemannHypothesis :=
  GaussianFoundations.Main.riemann

theorem Core.points : GaussianFoundations.Points.PointsAreZeros ∧
    GaussianFoundations.Points.ZerosArePoints ∧
    GaussianFoundations.Points.HardExampleExists :=
  GaussianFoundations.Points.main

theorem Core.scalars : GaussianFoundations.Points.ScalarsExist :=
  GaussianFoundations.Points.scalarsExist

theorem Core.presentations : MainClauses.ArithmeticGeometry.Zeros.PresentationsExist :=
  MainClauses.ArithmeticGeometry.Zeros.presentationsExist_holds

theorem Core.categories : GaussianFoundations.Statement.CategoriesGiveWeil :=
  GaussianFoundations.Bridge.categoriesGiveWeil
