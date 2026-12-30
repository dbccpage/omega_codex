import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.FiniteDepthValues
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.FiniteTests
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

noncomputable section

namespace SteinbergForms.Lifting.Field
open Topology IntegralOperators GaussianFoundations GaussianFoundations.Galois Maass Filter
open GaussianFoundations.Laurent (Op)
open RankTwoForms (ValuedField)
open SteinbergRankThree.Bundles.DeFinettiTheory (toMap stable stable_iff)
open RamanujanBound (moveOp)

theorem exists_fractions {A B C : Type} [Ring A] [Ring B] [Ring C] (f : A →+* B) (g : A →+* C) (ker : ∀ a, f a = 0 → g a = 0)
    (h : ∀ x, ∃ z a, (∀ b, Commute z b) ∧ (∀ y, Commute (f z) y) ∧ IsUnit (g z) ∧ f z * x = f a) : ∃ φ : B →+* C, ∀ a, φ (f a) = g a := by
  choose z a c d u e using h
  have key {x y b} (k : f y * x = f b) : g y * ((u x).unit⁻¹ * g (a x)) = g b := (u x).mul_left_cancel <| by
    rw [((c x y).map g).left_comm, ← mul_assoc (g (z x)), IsUnit.mul_val_inv, one_mul, ← sub_eq_zero]
    simpa using ker (y * a x - z x * b) (by simp [← e, ← k, (d ..).left_comm])
  obtain ⟨φ, key⟩ : ∃ φ : B → C, ∀ {x y b}, f y * x = f b → g y * φ x = g b := ⟨_, key⟩
  have old a : φ (f a) = g a := by simpa using @key (f a) 1 a
  refine ⟨.mk' ⟨⟨φ, by simpa using old 1⟩, fun x y => ((u y).mul (u x)).mul_left_cancel ?_⟩ fun x y => ((u y).mul (u x)).mul_left_cancel ?_, old⟩ <;>
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk] <;> conv_lhs => rw [← map_mul]
  · rw [key (b := a x * a y) (by rw [map_mul, mul_assoc, ← mul_assoc _ x, e, (d ..).left_comm, e, map_mul]), mul_assoc, ← mul_assoc _ (φ x), key (e x),
      ((c ..).map g).left_comm, key (e y), map_mul]
  rw [key (b := z y * a x + z x * a y) (by simp [← e, mul_add, mul_assoc, (d y (f (z x))).left_comm])]
  simp [← key (e _), mul_add, mul_assoc, ((c y (z x)).map g).left_comm]

variable {k K N : Lin} {I κ : Type} {S T : Set Site} {x y z : ℝ}

theorem toMap_injective : Function.Injective (toMap (M := N)) := fun _ _ e => Op.graph_inj.1 congr($(e).graph)

theorem exists_toOp (N : Lin) : ∃ φ : N.Map Unit Unit →+* Op N, ∀ f, toMap (φ f) = f := by
  have ex (f : N.Map Unit Unit) : ∃ r, toMap r = f := ((Op.exists_graph (Γ := f.graph)).2 (by simp)).imp fun _ e => Lin.Map.graph_injective e
  choose φ e using ex
  exact ⟨.mk' ⟨⟨φ, toMap_injective (e 1)⟩, fun f g => toMap_injective ((e _).trans congr($(e f) * $(e g)).symm)⟩
    fun f g => toMap_injective ((e _).trans congr($(e f) + $(e g)).symm), e⟩

theorem range_toMap (r : Op N) : (toMap r).range = r.range := by ext; simp [Laurent.unit_fun_eq, Laurent.exists_unit_fun]
theorem image_mul (r s : Op N) (X) : (toMap (r * s)).image X = (toMap r).image ((toMap s).image X) := by ext; simp

theorem excess_image₆ [Ranked N] (f : N.Map Unit Unit) (A B) : exc (f.image A) B = exc A (f.preimage B) := by
  rw [excess_eq_rank_sub_rank_inf₂, show f.image A ⊓ B = f.image (A ⊓ f.preimage B) by aesop, f.rk_image, f.rk_image, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc,
    inf_eq_right.2 (f.preimage_mono bot_le), sub_sub_sub_cancel_right]

theorem isUnit_of_norm [Ranked N] {r : Op N} (h : ‖r‖ = 1) : IsUnit r :=
  Op.isUnit_iff_bijective.2 ⟨Op.ker_eq_bot.1 (rk_eq_zero.1 (by rw [Op.rk_ker, h, sub_self])), Op.range_eq_top.1 (eq_of_le_of_rk_le le_top (by simp [h]))⟩

theorem rk_image_unit [Ranked N] {r : Op N} (u : IsUnit r) (X) : rk ((toMap r).image X) = rk X :=
  SteinbergRankThree.Bundles.DeFinettiTheory.turn_eq_image r X ▸ SteinbergRankThree.Bundles.DeFinettiTheory.rk_turn_graph u X

theorem map_move [Sited k] [Sited N] (j : SitedFieldEmbedding k N) (e) {ι : Type} [Finite ι] (X : k.Sub ι) : j (TestsBoundedBy.move e X) = TestsBoundedBy.move e (j X) := by
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨g, p⟩ := Site.exists_extend c e.injective.injOn
  rw [TestsBoundedBy.move_eq o p, TestsBoundedBy.move_eq (j.on o) p, j.map_perm]

variable [Tensor k] [Complete k] [IsRich k] [Tensor K] [ValuedField K] {j : SitedFieldEmbedding k K}

theorem exists_const (h : IsTrivialValuationOn j) : ∃ c : Op k →+* IntegralOperators K, ∀ b, val (c b) = toMap (b.map j.toHom) := by
  have ex (b : Op k) : ∃ a : IntegralOperators K, val a = toMap (Op.mapHom j.toHom b) := by
    obtain ⟨c, i, e⟩ := SteinbergRankThree.exists_integral_graph (R := j b.graph) (by
      rw [← RankTwoForms.ValuedField.red_map_of_test (θ := 1) (by rw [h one_pos, ← j.map_map, j.rk_eq]), ← j.map_map]; simp) (by simpa using (toMap b).rk_graph.le)
    exact ⟨.mk c i, Lin.Map.graph_injective (by simpa)⟩
  choose c e using ex
  exact ⟨.mk' ⟨⟨c, ext (by rw [e, map_one]; rfl)⟩, fun _ _ => ext (by simp only [map_mul, e]; rfl)⟩
    fun _ _ => ext (by simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_add, e]; rfl), e⟩

theorem rat_of_emb (j : SitedFieldEmbedding k K) (q : ℚ →+* IntegralOperators K) : Nonempty (ℚ →+* Op k) := by
  obtain ⟨φ, -⟩ := exists_toOp K
  refine (exists_fractions (Int.castRingHom ℚ) (Int.castRingHom (Op k)) (by simp) fun c => ⟨c.den, c.num, .all _, .all _, isUnit_of_norm ?_, by simp⟩).nonempty
  have u := (Nat.cast_ne_zero (R := ℚ).2 c.den_nz).isUnit.map ((φ.comp val).comp q)
  rw [map_natCast] at u
  rw [← Absolute.norm_map j, ← Op.mapHom_apply, map_natCast, map_natCast]
  exact (congrArg rk (Op.range_eq_top.2 (Op.isUnit_iff_bijective.1 u).2)).trans (by simp)

theorem exists_joinableValues (flat : ValuedFlat j ⊤) (q : ℚ →+* IntegralOperators K) {c : Op k →+* IntegralOperators K} (h : ∀ b, val (c b) = toMap (b.map j.toHom)) (e) :
    ∃ (D : ℝ → RamanujanBound.LenCat ℚ) (E : ∀ θ, Coef (IntegralOperators K) (D θ)), Deep atTop E ∧ ∀ θ, (E θ).JoinableValues c e := by
  obtain ⟨U, hosts⟩ := exists_universal (rat_of_emb j q).some
  have ex {θ} (p : 0 < θ) : ∃ (D : RamanujanBound.LenCat ℚ) (E : Coef (IntegralOperators K) D), (∀ t ∈ Set.Icc 0 θ, E.rk (power K t) = 1 - t / θ) ∧ E.JoinableValues c e := by
    obtain ⟨J⟩ := flat p U
    obtain ⟨D, Y, φ, r⟩ := Amalgam.exists_object (J.act.comp q)
    refine ⟨D, ⟨Y, φ.comp J.act⟩, fun t m => (r _).trans ((J.norm_act _).trans ?_), (hosts.move e).map (φ.comp J.old)
      (fun b _ z => congrArg φ (z ▸ (J.act_const ((graph_move e _).trans ?_)).symm)) fun T r s w a o => (J.commute (a := a) (s.image e) w o).map φ⟩
    · change RankTwoForms.ValuedField.Data.len (power K t).lattice _ / θ = _
      rw [lattice_power m.1, len_ball_unit m.2]; field_simp
    simp [h, moveOp, map_move]
  have p (θ : ℝ) : 0 < max θ 1 := by positivity
  choose D E r hosts using fun θ => ex (p θ)
  refine ⟨D, E, ⟨fun θ => ⟨_, (p θ).le, by simp [r θ _ ⟨(p θ).le, le_rfl⟩, (p θ).ne']⟩, fun θ => ?_, fun t z => ?_⟩, hosts⟩
  · simpa [r θ 0 ⟨le_rfl, (p θ).le⟩] using (E θ).isRank.power_pow le_rfl 0
  refine Tendsto.congr' (f₁ := fun θ => 1 - t / max θ 1) ((eventually_ge_atTop t).mono fun θ l => (r θ t ⟨z, le_max_of_le_left l⟩).symm) ?_
  simpa using ((tendsto_atTop_mono (le_max_left · (1 : ℝ)) tendsto_id).const_div_atTop t).const_sub 1

variable [Countable I] (𝒰 : Ultrafilter I) [GaussianFoundations.Unbounded (𝒰 : Filter I)]

instance instProductsUPow : Laurent.Products (FieldUltrapower 𝒰 K) := by
  have e : Families.supported (fun _ : I => K) = ⊤ := by unfold Families.supported; congr; ext; exact iff_true_intro Families.supported_of_countable
  obtain ⟨Λ, _⟩ : ∃ Λ : UltraOn (L := fun _ => K) 𝒰 ⊤ (FieldUltrapower 𝒰 K), Λ.Termwise := e ▸ ⟨FieldUltraproduct.ultra _ _, inferInstance⟩
  exact Laurent.products_ultra Λ fun _ => IsRich.out

variable (K) in
theorem exists_limitIntegers : ∃ f : (I → IntegralOperators K) →+* Op (FieldUltrapower 𝒰 K), (∀ a, (f a).graph = ulim 𝒰 fun i => (val (a i)).graph) ∧
    ∀ x S, S.Countable → On Sᶜ x.graph → ∃ (t : I → ℝ) (a : _), 0 ≤ t ∧ (∀ i, a i ∈ onSites K Sᶜ) ∧ f (fun i => power K (t i)) * x = f a := by
  obtain ⟨φ, e⟩ := exists_toOp K
  obtain ⟨f, h⟩ := RamanujanBound.exists_action_lim (FieldUltraproduct.ultra 𝒰 fun _ => K) (fun i => (φ.comp val).comp (Pi.evalRingHom (fun _ => IntegralOperators K) i))
    fun _ => Families.supported_of_countable
  replace h a : (f a).graph = ulim 𝒰 fun i => (val (a i)).graph := (h a).trans (congrArg _ (funext fun i => congr($(e (val (a i))).graph)))
  refine ⟨f, h, fun x S c o => ?_⟩
  obtain ⟨u, _, -, eq⟩ := exists_ultralimitMap (F := fun _ : I => (⊤ : SubField K)) (fun _ => IsRich.out) (φ := toMap x) (by simp)
  obtain ⟨N, top⟩ := GaussianFoundations.Unbounded.out (l := (𝒰 : Filter I))
  have ex i : ∃ t ≥ 0, ∃ a : IntegralOperators K, dist (val a).graph ((val (power K t)).comp (u i)).graph ≤ 2 * (1 / (N i + 1)) := by
    obtain ⟨⟨a, t, d⟩, le⟩ := SteinbergRankThree.Bop.exists_near (u i) (ε := 1 / (N i + 1)) (by positivity)
    refine ⟨|t|, by simp, .mk ((val (power K |t|)).comp a) ?_, ?_⟩
    · rw [RankTwoForms.ValuedField.act_comp]; refine (RankTwoForms.ValuedField.act_mono _ d).trans ?_
      simp only [IntegralOperators.power, val_mk, RankTwoForms.ValuedField.act_scalarMap, RankTwoForms.ValuedField.twist_ball, abs_abs]; gcongr; linarith [neg_abs_le t]
    grw [val_mk, Lin.Map.dist_graph, ← le, show (val (power K |t|)).comp a - (val (power K |t|)).comp (u i) = (val (power K |t|)).comp (a - u i) by ext; simp,
      Lin.Map.range, Lin.Map.image_comp, Lin.Map.rk_image_le]; rfl
  choose t p a near using ex
  have one : f (fun i => power K (t i)) * x = f a := by
    rw [← Op.graph_inj, Op.graph_mul, h, h, show x.graph = ulim 𝒰 fun i => (u i).graph by simpa using congr($(eq).graph).symm, ← ultralimit_relComp, eq_comm, ultralimit_eq_iff]
    exact squeeze_zero (g := fun i => 2 * (1 / (N i + 1))) (by simp) (by simpa only [Lin.Map.graph_comp] using near) (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp top).const_mul (2 : ℝ))
  obtain ⟨g, fix, off⟩ := exists_perm_off_family c (X := fun _ : Unit => x.graph) (fun _ => o) fun i => udiag 𝒰 K (val (a i)).graph
  have cp a : g • f a = f fun i => copy g (a i) := Op.graph_inj.1 (by simp only [Op.graph_smul, h, graph_copy, ultralimit_perm])
  refine ⟨t, fun i => copy g (a i), p, fun i => by simpa only [mem_onSites, graph_copy, ← SitedFieldEmbedding.map_perm, SitedFieldEmbedding.on_iff] using off i, ?_⟩
  rw [← cp, ← one, smul_mul', cp, show g • x = x from Op.graph_inj.1 (by simpa only [Op.graph_smul] using fix ())]
  congr 2; exact funext fun i => graph_inj (by rw [graph_copy, On.fixed (on_power ∅ _) (by simp)])

variable {n : ℕ} [NeZero n] [DecidableEq κ] (R : Factors n K κ) (w : κ → ℝ) (j) (e : Site ↪ Site)

structure Model where
  N : Lin
  [ranked : Ranked N]
  act : Op (FieldUltrapower 𝒰 K) →+* Op N
  Ψ : (I → Family K κ) → N.Sub Unit
  rk_eq {P : I → Family K κ} {x : ℝ} : R.Lately (𝒰 : Filter I) w P x → rk (Ψ P) = x
  image_le {P Q : I → Family K κ} {x y : ℝ} {a : Op (FieldUltrapower 𝒰 K)} : R.Lately (𝒰 : Filter I) w P x → R.Lately (𝒰 : Filter I) w Q y →
    (∀ d, (toMap (moveOp e a)).image (ulim 𝒰 (P · d)) ≤ ulim 𝒰 (Q · d)) → (toMap (act a)).image (Ψ P) ≤ Ψ Q
  pair {P Q : I → Family K κ} {x y z : ℝ} : R.Lately (𝒰 : Filter I) w P x → R.Lately (𝒰 : Filter I) w Q y → R.Lately (𝒰 : Filter I) w (P ⊓ Q) z → Ψ (P ⊓ Q) = Ψ P ⊓ Ψ Q ∧ Ψ (P ⊔ Q) = Ψ P ⊔ Ψ Q
  solvesCountableSystemsLimit : SolvesCountableSystems (fun b r => r = act (b.map ((udiag 𝒰 K).comp j).toHom)) fun T r => (∀ a, On Tᶜ a.graph → Commute r (act a)) ∧
    ∀ P x, R.Lately (𝒰 : Filter I) w P x → (∀ i d, On (e '' T)ᶜ (P i d)) → stable r (Ψ P)

attribute [instance] Model.ranked

variable {𝒰 R w j e}

theorem exists_net (flat : ValuedFlat j ⊤) (r : R.Regular (𝒰 : Filter I) w) (pos : ∀ c, 0 < w c)
    (off : ∀ c, (R.get c).sites ⊆ (Set.range e)ᶜ) {c : Op k →+* IntegralOperators K}
    (const : ∀ b, val (c b) = toMap (b.map j.toHom)) : ∃ (Λ : Type) (𝒱 : Ultrafilter Λ) (s : Λ → Finset κ) (p : Λ → I)
      (Z : ∀ i, Level c e (R.comap (Subtype.val : s i → κ) Subtype.val_injective)), Tendsto s 𝒱 atTop ∧ Tendsto p 𝒱 𝒰 ∧
      (∀ t : I → ℝ, 0 ≤ t → Tendsto (fun i => 1 - ‖(Z i).κ (power K (t (p i)))‖) 𝒱 (𝓝 0)) ∧
      (∀ {P x}, R.Lately (𝒰 : Filter I) w P x → Tendsto (fun i => rk ((Z i).Ψ ((P (p i)).res _))) 𝒱 (𝓝 x)) ∧
      ∀ {P Q x y z}, R.Lately (𝒰 : Filter I) w P x → R.Lately (𝒰 : Filter I) w Q y → R.Lately (𝒰 : Filter I) w (P ⊔ Q) z →
        Tendsto (fun i => exc ((Z i).Ψ (((P ⊔ Q) (p i)).res _)) ((Z i).Ψ ((P (p i)).res _) ⊔ (Z i).Ψ ((Q (p i)).res _))) 𝒱 (𝓝 0) := by
  classical
  obtain ⟨D, E, deep, hosts⟩ := exists_joinableValues flat R.rat.some const e
  have pos (s : Finset κ) : 0 < ∏ c : s, w c := Finset.prod_pos fun _ _ => pos _
  have ex (s : Finset κ × Finset (I → Family K κ)) := Factors.exists_levels (l := (𝒰 : Filter I)) (R := R.comap (Subtype.val : s.1 → κ) Subtype.val_injective)
    (fun c => off c.1) deep hosts (r.top Subtype.val Subtype.val_injective) (pos s.1) (s.2.image fun P i => (P i).res s.1)
  choose Z a b d using ex
  obtain ⟨𝒱, le⟩ := Ultrafilter.exists_le ((atTop : Filter (Finset κ × Finset (I → Family K κ))).curry ((𝒰 : Filter I).curry (atTop : Filter ℝ)))
  have up {X : Type} {f : (Finset κ × Finset (I → Family K κ)) × I × ℝ → X} {l}
      (h : ∀ᶠ s in atTop, Tendsto (fun i => f (s, i)) ((𝒰 : Filter I).curry atTop) l) : Tendsto f 𝒱 l := fun _ m => le (h.mono fun _ h => h m)
  have fst : Tendsto (Prod.fst : Finset κ × Finset (I → Family K κ) → _) atTop atTop := monotone_fst.tendsto_atTop_atTop fun s => ⟨(s, ∅), le_rfl⟩
  refine ⟨_, 𝒱, (·.1.1), (·.2.1), fun i => Z i.1 i.2, (fst.comp tendsto_fst).mono_left (le.trans curry_le_prod), ?_, fun t h => ?_, fun {P x} h => ?_, fun h k l => ?_⟩ <;>
    apply up <;> dsimp only
  · exact .of_forall fun _ => tendsto_fst.mono_left curry_le_prod
  · exact .of_forall (a · t h)
  · filter_upwards [fst.eventually h, eventually_ge_atTop (∅, {P})] with s h m
    simpa only [mul_div_cancel_right₀ _ (pos _).ne'] using b s _ (s.2.mem_image_of_mem _ (m.2 (Finset.mem_singleton_self P))) _ h
  filter_upwards [fst.eventually h, fst.eventually k, fst.eventually l] with s h k l
  exact (d s h k l :)

set_option maxHeartbeats 600000 in
theorem nonempty_model (flat : ValuedFlat j ⊤) (triv : IsTrivialValuationOn j) (r : R.Regular (𝒰 : Filter I) w) (pos : ∀ c, 0 < w c)
    (off : ∀ c, (R.get c).sites ⊆ (Set.range e)ᶜ) : Nonempty (Model j 𝒰 R w e) := by
  obtain ⟨c, const⟩ := exists_const triv
  obtain ⟨Λ, 𝒱, s, p, Z, big, lim, pow, size, sup⟩ := exists_net flat r pos off const
  obtain ⟨N, _, ⟨U⟩⟩ := Ultra.exists 𝒱 fun i => (Z i).N
  obtain ⟨op, graph⟩ := SteinbergRankThree.Bundles.DeFinettiTheory.exists_limOp U
  have image r X : (toMap (op r)).image (U.lim X) = U.lim fun i => (toMap (r i)).image (X i) := by
    simp only [Lin.Map.image, SteinbergRankThree.Bundles.DeFinettiTheory.graph_toMap, graph, Lin.Sub.relImage, U.lim_map _ trivial, U.lim_comap _ trivial, U.lim_inf trivial trivial]
  have norm r : Tendsto (‖r ·‖) 𝒱 (𝓝 ‖op r‖) := by
    have := U.tendsto_rk fun i => (r i).graph.map .snd
    rwa [U.lim_map _ trivial, ← graph] at this
  obtain ⟨f, gr, frac⟩ := exists_limitIntegers K 𝒰
  have unit (t : I → ℝ) (h : 0 ≤ t) : IsUnit (op fun i => (Z i).κ (power K (t (p i)))) := isUnit_of_norm (sub_eq_zero.1 (tendsto_nhds_unique ((norm _).const_sub 1) (pow t h))).symm
  obtain ⟨act, old⟩ := exists_fractions f (op.comp (RingHom.pi fun i => (Z i).κ.comp (Pi.evalRingHom _ (p i)))) (fun a z => by
    have := tendsto_rk_ultralimit 𝒰 fun i => (val (a i)).graph.map .snd
    rw [ultralimit_map₂, ← gr, z] at this
    refine Absolute.norm_sub_eq_zero.1 (.trans (congrArg _ (sub_zero _)) (tendsto_nhds_unique (norm _) (squeeze_zero (fun _ => rk_nonneg _) (fun i => (Z i).norm_le _) ?_)))
    exact (Tendsto.comp (g := fun i => rk ((IntegralOperators.val (a i)).graph.map .snd)) (this.trans_eq (congrArg _ Absolute.norm_op_zero)) lim).congr fun _ =>
      congrArg rk (by ext; simp [Lin.Map.image, Lin.Sub.relImage])) fun x => by
      obtain ⟨t, a, h, -, z⟩ := frac x ∅ (by simp) (by simp)
      exact ⟨_, a, fun _ => funext fun _ => commute_power .., fun y => Absolute.commute_of_on (S := ∅) (gr _ ▸ on_ultralimit (.of_forall fun _ => on_power ..)) (by simp), unit t h, z⟩
  replace old a : act (f a) = op fun i => (Z i).κ (a (p i)) := old a
  obtain ⟨Ψ, val⟩ : ∃ Ψ : (I → Family K κ) → N.Sub Unit, ∀ P, Ψ P = U.lim fun i => (Z i).Ψ ((P (p i)).res _) := ⟨_, fun _ => rfl⟩
  have rank {P x} (h : R.Lately (𝒰 : Filter I) w P x) : rk (Ψ P) = x := val P ▸ tendsto_nhds_unique (U.tendsto_rk _) (size h)
  have le {P Q x y a} (h : R.Lately (𝒰 : Filter I) w P x) (k : R.Lately (𝒰 : Filter I) w Q y) (l : ∀ i d, (IntegralOperators.val (move e (a i))).image (P i d) ≤ Q i d) :
      (toMap (act (f a))).image (Ψ P) ≤ Ψ Q := by
    rw [old, val, val, image]; exact U.lim_mono ((big.eventually (Eventually.and h k)).mono fun i h => (Z i).image_le (h.1.stable _) (h.2.stable _) fun _ => l ..)
  have mono {P Q x y} (h : R.Lately (𝒰 : Filter I) w P x) (k : R.Lately (𝒰 : Filter I) w Q y) (l : P ≤ Q) : Ψ P ≤ Ψ Q :=
    fun x m => le (a := 1) h k (fun i d => by simpa using l i d) (Lin.Map.mem_image.2 ⟨x, m, by simp⟩)
  refine ⟨N, act, Ψ, rank, fun {P Q x y u} h k l => ?_, fun {P Q x y z} h k i => ?_, (SolvesCountableSystems.pi fun i => (Z i).solvesCountableSystemsLevel).map op (fun b r z => ?_) fun T r t h => ⟨fun u o => ?_,
    fun P x k o => val P ▸ stable_lim U (graph r) ((big.eventually k).mono fun i k => (h i).2 _ (k.stable _) fun _ => o ..)⟩⟩
  · obtain ⟨t, a, nn, -, z⟩ := frac u ∅ (by simp) (by simp)
    have mv a X : (toMap (moveOp e (f a))).image (ulim 𝒰 X) = ulim 𝒰 fun i => (IntegralOperators.val (move e (a i))).image (X i) := by
      obtain ⟨S, c, o⟩ := Site.exists_large (eventually_countable_forall.2 fun i => eventually_on (IntegralOperators.val (a i)).graph)
      obtain ⟨g, q⟩ := Site.exists_extend c e.injective.injOn
      rw [ultralimit_image, moveOp_eq (gr a ▸ on_ultralimit (.of_forall o)) q]
      exact congrArg (Lin.Map.image · _) (Lin.Map.graph_injective (by
        simp only [SteinbergRankThree.Bundles.DeFinettiTheory.graph_toMap, Op.graph_smul, ultralimitMap, Lin.Map.graph_ofGraph, gr, graph_move, TestsBoundedBy.move_eq (o _) q, ultralimit_perm]))
    have scalar i X : (IntegralOperators.val (move e (power K (t i)))).image X ≤ X := image_le_of_on (S := ∅) (by rw [move_power]; exact IntegralOperators.on_power ..) (by simp)
    have near d : Tendsto (fun i => exc ((IntegralOperators.val (move e (a i))).image (P i d)) (Q i d)) 𝒰 (𝓝 0) := by
      rw [← ultralimit_le_iff, ← mv, ← z, map_mul, image_mul]; grw [l, mv]; exact ultralimit_mono₄ (.of_forall fun _ => scalar ..)
    have sub : R.Lately (𝒰 : Filter I) w (fun i d => P i d ⊓ (IntegralOperators.val (move e (a i))).preimage (Q i d)) x := (Eventually.and h k).mono fun s ⟨h, k⟩ => by
      refine (Factors.has_congr (fun i => (h.stable i).inf (Q := fun d => (IntegralOperators.val (move e (a i))).preimage ((Q i).res s d)) fun c _ _ e s m x y => ?_) h.stable
        (fun _ _ => inf_le_left) fun d => squeeze_zero (by simp) (fun i => ?_) (near (Function.extend (Prod.map Subtype.val id) d 0))).2 h
      · refine Lin.Map.image_le_iff.2 fun v n => Lin.Map.mem_preimage.2 (Lin.Map.mem_preimage.2 (k.stable i c _ _ e s m x y
          (Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_preimage.1 n, ?_⟩)))
        exact congr(IntegralOperators.val $((IntegralOperators.commute (move_mem_range _ (a i)) (onSites_mono (off c) (Factor.act_mem _ _ _ x y s))).eq) v).symm
      simp [Family.res, excess_image₆, excess_eq_rank_sub_rank_inf₂ (P i _)]
    have eq := eq_of_le_of_rk_le (le (a := fun i => power K (t i)) k k fun _ _ => scalar ..) (rk_image_unit (old _ ▸ unit t nn) _).ge
    have := le (a := a) sub k fun _ _ => Lin.Map.image_le_iff.2 inf_le_right
    rw [eq_of_le_of_rk_le (mono sub h fun _ _ => inf_le_left) (by rw [rank sub, rank h]), ← z, map_mul, image_mul, ← eq] at this
    intro v m
    obtain ⟨v', m, e⟩ := Lin.Map.mem_image.1 (this (Lin.Map.mem_image.2 ⟨v, m, rfl⟩))
    rwa [← show v' = v from funext fun i => (Op.isUnit_iff_bijective.1 (old (fun i => power K (t i)) ▸ unit t nn)).1 (congrFun e i)]
  · have s : R.Lately (𝒰 : Filter I) w (P ⊔ Q) (x + y - z) := (Eventually.and h (Eventually.and k i)).mono fun _ h => by
      rw [sub_mul, add_mul]; exact (h.1.inf_iff_sup h.2.1).1 h.2.2
    have eq : Ψ (P ⊔ Q) = Ψ P ⊔ Ψ Q := (sup_le (mono h s le_sup_left) (mono k s le_sup_right)).antisymm' <| by
      simpa [val] using U.lim_le_iff.2 (sup h k s)
    exact ⟨eq_of_le_of_rk_le (le_inf (mono i h inf_le_left) (mono i k inf_le_right))
      (by linarith [rank h, rank k, rank i, eq ▸ rank s, rk_sup_add_inf (Ψ P) (Ψ Q)]), eq⟩
  · rw [funext z, ← old fun _ => c b]; exact congrArg _ (Op.graph_inj.1 (by simp [-Op.graph_inj, gr, const]))
  obtain ⟨t, a, nn, o, z⟩ := frac u T t o
  have comm a (o : ∀ i, a i ∈ onSites K Tᶜ) : Commute (op r) (act (f a)) := old a ▸ Commute.map (funext fun i => (h i).1 _ (o _)) op
  refine (old (fun i => power K (t i)) ▸ unit t nn).mul_left_cancel ?_
  rw [← (comm _ fun _ => on_power ..).left_comm, ← mul_assoc _ _ (op r), ← map_mul, z, comm a o]

end SteinbergForms.Lifting.Field
