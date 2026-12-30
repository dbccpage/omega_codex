import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.BandTests
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.ShtukaStages
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Main

noncomputable section
namespace FormsAsCovers.Tests.Global
open GaussianFoundations.Laurent (Op)
open scoped Grand.Volume
open GaussianFoundations Grand Grand.Limit NumberField Filter FormsAsCovers.Graph
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]
  {P : Type} [PairPlaces n P] {J : Joined L n} (h : Realises P J.numbers (tropical n)) (two : 2 ≤ frank n)
include h two

theorem exists_sharp (N : ℕ) [NeZero N] {r : ℝ} (pos : 0 < r) :
    ∃ K : Charts {p : P | (pair p).chain.z = 0} (fun p => (pair p).chain) (fun p => graph (pair p).det) N, K.ε ≤ r :=
  have c := PairPlaces.chains P
  exists_charts ⟨c.unit, c.bound⟩ two (fun p _ => c.fixed p) (fun _ f => f) (fun p _ => h.mem p) pos

theorem shtuka_space_rich_neBot (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] : (space {p : P | (pair p).chain.z = 0}).rich.NeBot := by
  have dim : 2 * frank n = 2 * frank n - 1 + 1 := by omega
  have unit (φ) : (fun p : P => (pair p).val φ) ∈ units P := add_mem ((PairPlaces.chains P).unit _) ((PairPlaces.dets P).unit _)
  have ex := Stage.exist (K := Op J.k.lin) h.computes dim
    (fun u => ⟨fun m => (PairPlaces.exists_exponent m).imp fun _ e => (funext e).symm, fun ⟨φ, e⟩ => e ▸ unit φ⟩)
    fun s => by obtain ⟨E, a, b, f, X, -, -, c, d, -⟩ := J.variety s; exact ⟨E, a, b, f, X, c, d⟩
  obtain ⟨v⟩ : Nonempty (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld n))) :=
    (IsDedekindDomain.HeightOneSpectrum.equivMaximalSpectrum (RingOfIntegers.not_isField _)).nonempty
  have m := neg_mem (unit_leg (P := P) (v := v))
  refine not_imp_comm.1 (fun (no : ¬_) => eventually_false_iff_eq_bot.2 (not_neBot.1 no)) fun no => ?_
  obtain ⟨H, t, c, l, k⟩ := Stage.exists_algebra_convex_divisors_act (K := Op J.k.lin) (U := J.Q ∘ fun p : P => (pair p).val) (Y := space _) (fun _ x => x) no
    (by obtain ⟨s, ne, e⟩ := J.polytope; rw [e]; exact .sup' ne fun φ _ => .of_unit (unit φ))
    (by rw [sup_of_le_left fun _ => J.nonneg _, Stage.volume_eq h.computes dim J.polytope]; exact div_pos J.big (by positivity))
  obtain ⟨S, has⟩ := ex.stages (c.insert _) (Set.insert_subset m l)
  obtain ⟨big, mem, k⟩ := k S fun u i => has u (.inr i)
  obtain ⟨φ, e⟩ := skolem.1 (has _ (.inl rfl))
  refine k ⟨_, H, mem, rfl⟩ (by convert zero_mem _ using 1; exacts [sub_self _, inferInstance]) (Stage.isFibre big m e fun p => ?_).filtration R
  have a := mul_nonneg ((pair p).chain.zFin_nonneg v) (GraphBandOrders.step_pos (v := v)).le
  by_cases z : (pair p).chain.z = 0
  · simpa [pole, leg, z] using a
  · simpa [pole, leg, z, (pair p).chain.zFin_of_z_pos ((pair p).chain.z_nonneg.lt_of_ne' z)]
      using mul_pos (div_pos (GraphBandOrders.step_pos (v := v)) (Nat.cast_pos.2 (NeZero.pos (fdeg n)))) ((pair p).chain.z_nonneg.lt_of_ne' z)

end FormsAsCovers.Tests.Global
