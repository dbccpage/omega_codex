import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.PascalLineProjections
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.UnsmoothedDerivatives

noncomputable section
namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Square Planes Cells
open Maass.Reduction.ValuationRanks.Valuations (ord HasValue)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  (Φ : HugePrime Q W) {ι κ : Type} [Finite ι] [Finite κ]

abbrev index : Ultrafilter (ℕ × RayPrime) := uiter (hyperfilter ℕ) fun _ => Φ.𝒰.map Φ.p

theorem exists_point : ∃ x : Galois.Point (FieldUltrapower Φ.index L) Φ.Star, ∀ {ι : Type} [Finite ι] (X : _ → L.Sub ι),
    x (ulim Φ.index X) = Φ.pow.lim fun n => Φ.limit.lim fun i => X (n, Φ.p i) :=
  ⟨Φ.pow.point.comp (((Φ.limit.point.comp (FieldUltraproduct.reindex (𝒰 := Φ.𝒰.map Φ.p) (𝒱 := Φ.𝒰) (f := Φ.p) (fun _ => L) fun _ => id).toPoint).upow _).comp
    (FieldUltraproduct.iterate _ _ fun _ _ => L).toPoint), fun X => congrArg (Φ.pow.point ·) <|
      (congrArg (Galois.Point.upow _ _ ·) (FieldUltraproduct.iterate_ultralimit (M := fun _ _ => L) X)).trans (by
        simpa [ValuedLimit.lim] using congrArg (ulim (hyperfilter ℕ)) (funext fun n =>
          congrArg (Φ.limit.point ·) (FieldUltraproduct.reindex_ultralimit (𝒰 := Φ.𝒰.map Φ.p) (𝒱 := Φ.𝒰) (f := Φ.p) (fun _ => L) (fun _ => id) fun q => X (n, q))))⟩

def point : Galois.Point (FieldUltrapower Φ.index L) Φ.Star := Φ.exists_point.choose

theorem point_ultralimit (X : _ → L.Sub ι) : Φ.point (ulim Φ.index X) = Φ.pow.lim fun n => Φ.limit.lim fun i => X (n, Φ.p i) := Φ.exists_point.choose_spec X

theorem hasLim_prime (X : RayPrime → L.Sub ι) : HasLim fun i => X (Φ.p i) := by
  choose S c o using fun q => exists_on (X q)
  exact .of_on (Set.countable_iUnion c) fun _ => On.mono (o _) (Set.subset_iUnion ..)

theorem test_mem {f : Mat ι κ} {X θ} {s : Set ℝ} (c : IsClosed s) (t : 0 < θ)
    (h : ∀ᶠ j in Φ.index, ∀ v, 0 < ord (power W j.2 1) v → testAt (power W j.2 1) v θ f (X j) ∈ s) : test θ f (Φ.point (ulim Φ.index X)) ∈ s := by
  rw [point_ultralimit]
  refine c.mem_of_tendsto (Φ.pow.tendsto_test f _ t) ((eventually_uiter.1 h).mono fun n h => ?_)
  have := Φ.hasLim_prime fun q => X (n, q)
  simpa using! c.mem_of_tendsto (Φ.limit.tendsto_test f (fun i => X (n, Φ.p i)) t) (((eventually_map.1 h).and Φ.eventually_places).mono fun _ k => k.1 _ k.2.2)

@[reducible] def frobenius : Frobenius.Huge Φ.Star.Res W where
  J := ℕ × RayPrime
  𝒰 := Φ.index
  q := Prod.snd
  tendsto_q _ m := eventually_uiter.2 (.of_forall fun _ => Φ.tendsto_primes m)
  point := ValuedField.red.comp Φ.point
  exists_value F a h d := by
    obtain ⟨Γ, e⟩ : ∃ Γ, Φ.point (ulim _ fun j => (Frobenius.act W (F j).chart (a j)).graph) = Γ := ⟨_, rfl⟩
    have r : rk (ValuedField.red Γ) = 1 := by simp [← e]
    have t : (ValuedField.red Γ).map .fst = ⊤ := eq_of_le_of_rk_le le_top <| ge_of_tendsto (tendsto_test_zero ..) <| eventually_nhdsWithin_of_forall fun θ p =>
      le_of_forall_pos_le_add fun ε z => sub_le_iff_le_add.1 <| e ▸ Φ.test_mem (s := .Ici _) isClosed_Ici p ((d _ (neg_lt_zero.2 (mul_pos z p))).mono fun j k v o => by
        simpa using Frobenius.le_testAt (F j) o (h j) (by simpa using k) z.le p)
    exact ⟨.ofGraph _ t (by simpa [t, r] using rk_map_fst_add (ValuedField.red Γ)), by rw [Lin.Map.graph_ofGraph, ← e]; rfl⟩
  value_zero F a θ h p d := by
    suffices ∀ Γ : Φ.Star.Res.Sub (Unit ⊕ Unit), rk Γ = 1 → rk (Γ.map .snd) ≤ 0 → Γ = (0 : Φ.Star.Res.Map Unit Unit).graph from this _ (by simp) <|
      (rk_map_red_le_test _ _ p).trans (Φ.test_mem (s := .Iic 0) isClosed_Iic p (d.mono fun j k _ o => Frobenius.testAt_le (F j) o (h j) k p))
    exact fun Γ r z => eq_of_le_of_rk_le (fun y m => Lin.Map.mem_graph.2 (by
      simpa [eq_comm] using Lin.Sub.map_le_iff.1 (eq_of_le_of_rk_le bot_le (z.trans rk_bot.ge)).ge m)) (by simp [r])

theorem frobenius_lim (X : _ → L.Sub ι) : Φ.frobenius.lim X = ValuedField.red (Φ.pow.lim fun n => Φ.limit.lim fun i => X (n, Φ.p i)) :=
  congrArg (ValuedField.red ·) (Φ.point_ultralimit X)

variable {Φ} in
theorem exists_lift {f d g : _ → L.Map Unit Unit} {U} {d' g' : Φ.Star.Map Unit Unit} (h : Φ.frobenius.HasValue f U) (e : ∀ j, f j * d j = d j * g j)
    (hd : Φ.point (ulim _ fun j => (d j).graph) = d'.graph) (hg : Φ.point (ulim _ fun j => (g j).graph) = g'.graph) :
    ∃ V, HasValue ValuedField.red.toSpec V U ∧ V * d' = d' * g' := by
  change ValuedField.red (Φ.point _) = _ at h
  obtain ⟨V, v⟩ := exists_graph_of_poleLen (X := Φ.point (ulim _ fun j => (f j).graph)) (by rw [poleLen_eq_zero.2 (by rw [h]; simp)]; simp) (by simp)
  refine ⟨V, (congrArg (ValuedField.red ·) v).trans h, ?_⟩
  rw [ultralimit_graph] at v hd hg
  have a := HasValue.comp (x := Φ.point.toSpec) v.symm hd; have b := HasValue.comp (x := Φ.point.toSpec) hd hg
  rw [← ultralimitMap_comp] at a b
  exact a.unique (by simpa only [← Lin.Map.mul_eq_comp, e] using b)

variable (D : Series.Shape W)

theorem _root_.RankTwoForms.Integers.Series.Shape.exists_line : ∃ g : Equiv.Perm Site,
    Disjoint (D.P.sites ∪ D.C.sites ∪ D.Z.sites ∪ D.Y.sites ∪ D.line ∪ D.sources) (g '' D.line) :=
  have c {M} (F : Frame W M) : F.sites.Countable := F.chart.sites.countable_toSet
  (exists_copy Set.countable_empty D.finite.countable (by simp [c, D.finite.countable, D.countable]) (by simp)).imp fun _ => And.right

def _root_.RankTwoForms.Integers.Series.Shape.second : Equiv.Perm Site := D.exists_line.choose

theorem _root_.RankTwoForms.Integers.Series.Shape.disjoint_second :
    Disjoint (D.P.sites ∪ D.C.sites ∪ D.Z.sites ∪ D.Y.sites ∪ D.line ∪ D.sources) (D.second '' D.line) := D.exists_line.choose_spec

@[reducible] def setting : Frobenius.Setting Φ.Star.Res W where
  __ := D
  toHuge := Φ.frobenius
  t j := j.2.gen
  val_t j := j.2.norm_gen
  n := Prod.fst
  tendsto_n := tendsto_fst_uiter.mono_right Nat.hyperfilter_le_atTop
  Mq j := D.Mq j.2
  level j := D.level j.2
  Q j := D.Q j.2
  Q' j := (D.Q j.2).move D.second
  lines := D.line ∪ D.second '' D.line
  sources := D.Y.sites ∪ D.sources
  countable_lines := (D.finite.union (D.finite.image _)).countable
  countable_sources := D.Y.chart.sites.countable_toSet.union D.countable
  Q_le j := (D.Q_le j.2).trans Set.subset_union_left
  Q'_le j := by grw [Frame.sites_move, D.Q_le]; simp
  Q_Q' j := by have := D.disjoint_second; rw [Frame.sites_move]; exact Disjoint.mono (D.Q_le _) (Set.image_mono (D.Q_le _))
                (this.mono_left fun _ m => .inl (.inr m))
  apart := by
    have a := D.apart; have b := D.disjoint_second
    generalize D.second '' D.line = Λ at *
    simp at a b ⊢; tauto

end RankTwoForms.Integers.HugePrime
