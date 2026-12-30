import Gln.GaussianModel.RankTwo.Descent.DirectImage.StageBox
import Gln.GaussianModel.RankTwo.Descent.DirectImage.Closure.SiteTransport

noncomputable section
namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Filter Topology
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {Y : Presented k S} {f : SitedFieldEmbedding S.const.lin k}
  {P : Set Site → k.Sub Unit → ℝ → k.Sub Unit → Prop} {d : ℝ} {Q X : ℕ → Sys (Fun k)}

theorem Term.over {T₀ T₂ t τ a' ε θ γ c A₀} {D : ThickenedDiagonal S T₀ t τ a' ε} (C : Term T₂ θ γ c D Y f P A₀) :
    C.Q.Over (S.surf.map f).V.const (S.surf.map f).V.field ∧ C.X.Over (S.surf.map f).V.const (S.surf.map f).V.field := by
  obtain ⟨e, h⟩ := S.surf.isChange f
  have le : consts k ≤ (S.surf.map f).V.field := (S.surf.map f).const_eq.ge.trans (S.surf.map f).V.le
  have ker : (S.surf.map f).V.field C.ker := Class.sup _ (by rw [← fn_eq]; simpa [h, fn] using e.field (S.toSurf.field (X := D.A ⊔ A₀) trivial)) (le C.const_K)
  rw [Surf.const_eq]
  exact ⟨Sys.over_sys.2 ⟨Class.inf _ C.const_free (up_mem f C.mem_g), ker, by simpa [Term.Q] using C.pos.trans_le C.ranks.2.2.2.1⟩,
    Sys.over_sys.2 ⟨C.const_source, Class.inf _ (le C.const_source) (Class.sup _ (Class.inf _ (le C.const_free) ker) (le C.mem_L)), by simpa [Term.X] using C.pos⟩⟩

theorem IsRoughBox.over {z η V} (h : IsRoughBox S z η V) : V.Over S.const ⊤ := by
  obtain ⟨B, b, rfl⟩ := h
  exact .prod fun i _ => b.over i

theorem over_fn {N A : Ω.Sub Unit} (h : (sys N A).Over S.const ⊤) : (sys (fn S f N) (fn S f A)).Over (consts k) ⊤ := by
  rw [Sys.over_sys] at h ⊢
  exact ⟨fn_eq f N ▸ up_mem f h.1, trivial, by simpa using h.2.2⟩

theorem HasCostSectionBound.of_covers (h : HasCostSectionBound S f d Q) (c : (family S f).Covers Q X) : HasCostSectionBound S f d X := by
  intro ε ε0
  obtain ⟨η, η0, h⟩ := h _ (half_pos ε0)
  refine ⟨η, η0, fun z z1 N A b e e0 => ?_⟩
  filter_upwards [h z z1 N A b e e0, c _ (half_pos ε0)] with n h c t
  obtain ⟨N', A', κ, pad, h⟩ := h t
  refine ⟨N', A', κ, pad, fun Λ l => ?_⟩
  rw [show (family S f).const n = consts k from Surf.const_eq _] at c
  have := c _ ((over_fn (f := f) pad.over).mul (over_fn (f := f) b.over)) _ (mul_nonneg l pad.pos.le)
  simp only [← mul_assoc] at this
  linarith [h Λ l, mul_nonneg (mul_nonneg ε0.le (sq_nonneg z)) pad.pos.le]

variable (Y f P) in
def Enough (A : ℕ → Ω.Sub Unit) : Prop := ∀ (N B : Ω.Sub Unit), ∀ δ > 0, ∃ i, ∃ e > 0, ∀ {T₀ t τ a' ε T₂ A₀ c γ θ R T V} {D : ThickenedDiagonal S T₀ t τ a' ε}
  (C : Core D Y f P T₂ A₀ c γ θ), 3 * θ ≤ 1 → Y.sites ⊆ T₀ → Set.Countable T → Y.sites ∪ C.T ∪ D.T ∪ D.T' ∪ T₂ ∪ R ⊆ T → On Tᶜ (A i) →
    On (T \ (Y.sites ∪ C.T ∪ D.T ∪ D.T' ∪ T₂)) V → C.Holds R (A i ⊔ V) (e * (1 - rk V)) →
      ∃ g, On Tᶜ (perm g N) ∧ On Tᶜ (perm g B) ∧ C.Holds R (perm g B ⊔ V) (δ * (1 - rk V))

theorem exists_model_of (fatPointFilter : HasFats S) (pads : HasPads S) (boxes : BoxesAreEven S) (bound : HeightCostBoundsDegree S) {A : ℕ → Ω.Sub Unit}
    (hA : ∀ i, rk (A i) < 1 ∧ On Y.sitesᶜ (A i)) (enough : Enough Y f P A) (d0 : 0 ≤ d) (deg : Y.HasDegree f d) (sound : Y.Sound f) (supply : Y.Supplies P) :
    ∃ X, (∀ M : Y.Meaning f, M.IsModel d X) ∧ Y.IsLinear f P d X := by
  classical
  obtain ⟨R, dR, cR, oA⟩ := On.exists_countable_family fun i => (hA i).2
  obtain ⟨η, η0, stage⟩ := exists_stage fatPointFilter pads d0 deg sound supply cR (by sites)
  obtain ⟨q, onto⟩ := @exists_surjective_nat (Set.Ioc (0 : ℚ) 1) ⟨1, by simp⟩ _
  obtain ⟨θ, θ0, θ1⟩ : ∃ θ : ℕ → ℝ, (∀ n, 0 < θ n) ∧ ∀ n, 16 * θ n = 1 / (n + 1) := ⟨fun n => 1 / (n + 1) / 16, fun n => by positivity, fun n => by ring⟩
  have small {e} (p : 0 < e) : ∀ᶠ n in hyperfilter ℕ, 22 * θ n ≤ e :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos p)).filter_mono Nat.hyperfilter_le_atTop).mono fun n _ => by linarith [θ1 n]
  have mem (i : ℕ) : ∀ᶠ n in hyperfilter ℕ, i ∈ Finset.Iic n := by simpa using (eventually_ge_atTop i).filter_mono Nat.hyperfilter_le_atTop
  have s (n) := (stage (θ n) ((Finset.Iic n).image (q · |>.1)) ((Finset.Iic n).image A) (θ0 n) (by rw [θ1]; bound) (by simp) (by simp)
    (Finset.forall_mem_image.2 fun i _ => (q i).2) (Finset.forall_mem_image.2 fun i _ => ⟨(hA i).1, oA i⟩)).some
  have listed {a : ℚ} (p : 0 < a) (l : a ≤ 1) : ∀ᶠ n in hyperfilter ℕ, a ∈ (Finset.Iic n).image (q · |>.1) :=
    let ⟨i, e⟩ := onto ⟨a, p, l⟩
    (mem i).mono fun _ m => Finset.mem_image.2 ⟨i, m, by rw [e]⟩
  have serves : ∀ ε > 0, ∃ η > 0, ∀ a : ℚ, 0 < a → a ≤ 1 → ∀ z ≥ 1, ∀ V h, (z + a + d) ^ 2 + ε * z ^ 2 ≤ h → IsRoughBox S z η V →
      ∀ᶠ n in hyperfilter ℕ, (s n).Serves a V h ε := by
    intro ε ε0
    obtain ⟨δ, δ0, δε⟩ := exists_pos_mul_lt ε0 (18 * ((2 + d) ^ 2 + 1))
    obtain ⟨γ, γ0, even⟩ := boxes _ (η0 δ δ0)
    refine ⟨γ, γ0, fun a a0 a1 z z1 V h big box => ?_⟩
    obtain ⟨N, B, rfl⟩ := V.exists_rep
    have v0 : 0 < δ * exc N B := mul_pos δ0 (Sys.over_sys.1 box.over).2.2
    obtain ⟨i, e, e0, move⟩ := enough N B _ v0
    filter_upwards [small γ0, small v0, small e0, mem i, listed a0 a1] with n l₁ l₂ l₃ mi ma
    obtain ⟨b, fine, -, holds⟩ := (s n).box a ma
    have ⟨⟨_, _, _⟩, ⟨_, sub, _⟩, _, _, _, _, p⟩ :=
      And.intro (s n).sites <| And.intro (s n).C.sites <| And.intro (s n).C.off <| And.intro (s n).D.off <| And.intro (s n).D.off' <| And.intro (oA i) (θ0 n)
    have E0 := (s n).C.ranks.1
    obtain ⟨g, oN, oB, holds⟩ := move (V := (s n).B a) (R := (s n).T₄ ∪ (s n).T₂) (s n).C.toCore (by linarith [(s n).C.small.2.2.1]) sub (s n).countable_used
      (by unfold Stage.used; sites) (by unfold Stage.used; sites) (by unfold Stage.used; sites) fun _ _ h₁ h₂ h₃ h₄ h₅ =>
        (holds _ (Finset.mem_image_of_mem _ mi) _ _ h₁ h₂ h₃ h₄ h₅).trans (by
          gcongr (_ + ?_ * (1 - rk ?_)) * _
          exacts [sub_nonneg.2 (rk_le_one _), by linarith, le_sup_right])
    rw [← sys_perm g] at box ⊢
    exact (s n).serves ma (mod_cast a0.le) (mod_cast a1) d0 z1 δ0.le oN oB (even _ _ _ _ z1 box (fine.mono (by linarith [(s n).small.2])))
      (by simpa using holds) (by rw [Emb.excess_hom_eq]; linarith) (by linarith) big
  have covers : (family S f).Covers (s · |>.C.Q) (s · |>.C.X) := fun e p => (small p).mono fun n l =>
    show Sys.Covers (S.surf.map f).V.const _ _ _ from (S.surf.map f).const_eq ▸ (s n).C.covers.mono l
  have cost : HasCostSectionBound S f d (s · |>.C.Q) := fun ε ε0 => (serves ε ε0).imp fun η h => ⟨h.1, fun z z1 N A b e e0 => by
    filter_upwards [h.2 1 one_pos le_rfl z z1 _ _ le_rfl b, small e0, listed one_pos le_rfl] with n v l m t
    simpa only [Rat.cast_one] using (s n).cost (e := e) m (by linarith [θ0 n]) v t⟩
  obtain ⟨rational, degree⟩ := bound k f d _ d0 (.of_forall fun n => (s n).C.over.2) (cost.of_covers covers)
  choose! ζ ζ0 serves using serves
  refine ⟨_, fun M => ⟨rational, degree, fun n => ?_, fun n => (s n).C.copy, ζ, ζ0, fun a a0 a1 e e0 𝒱 h => ?_⟩, _, .of_forall fun n => (s n).C.over.1, cost, covers, fun n => ?_⟩
  · obtain ⟨g, a, b⟩ := sys_eq_iff.1 (Sys.sys_source (s n).C.X).symm
    rw [← a, ← b, Emb.le_iff]; exact inf_le_left
  · filter_upwards [𝒱.eventually_all.2 fun p m => let ⟨ε0, z, z1, big, b⟩ := h p m; serves _ ε0 a a0 a1 z z1 _ _ big b, small e0, listed a0 a1] with n v l m
    exact .of_meaning M _ ((s n).shares m (by linarith [θ0 n]) v M)
  · obtain ⟨R, K, ε, U, lin, good, l, sub, eU, eK⟩ := (s n).C.good
    obtain ⟨p, -, r₁, r₂, -⟩ := (s n).C.ranks
    refine ⟨R, K, ε, U, _, (s n).D.A ⊔ (s n).A₀, lin, good, ?_, Class.inf _ (s n).D.const (s n).C.mem_g, by sites [(s n).D.on_N, (s n).C.on_g],
      by sites [(s n).D.on_A, (s n).C.on_A₀], by rw [fn_eq, fn_eq, eU, eK, Hom.map_inf, ← inf_assoc]; rfl⟩
    rw [div_eq_mul_one_div, ← θ1]; nlinarith [θ0 n]

end RankTwoForms.Descent.Image
