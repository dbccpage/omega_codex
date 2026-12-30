import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.CompleteSystemModule
import Gln.GaussianModel.RankTwo.Heights.Frames.Links.Basic

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Limit FinModule

theorem FinModule.alike_presented {K : Lin} [Tensor K] [ValuedField K] {α : Type} [Countable α] {T : Set Site} {θ v w : ℝ} (Φ : α → K.Sub (Unit ⊕ Unit))
    (cT : T.Countable) (p : 0 ≤ θ) (v0 : 0 < v) (w0 : 0 < w) : Alike T (θ * |v - w|) (presented θ v Φ) (presented θ w Φ) := by
  wlog l : v ≤ w generalizing v w
  · exact abs_sub_comm w v ▸ (this w0 v0 (le_of_not_ge l)).symm
  obtain ⟨S, cS, o⟩ := (presented θ v Φ).exists_lies
  obtain ⟨Z, z, r⟩ : ∃ Z : K.Sub Unit, On (T ∪ S)ᶜ Z ∧ rk Z = v / w := by
    obtain ⟨Z, -, -, -, r⟩ := rich_top.exists_between (N' := (⊥ : K.Sub Unit)) (N := ⊤) (t := v / w) trivial trivial le_top (by simp; positivity) (by simpa [div_le_one w0])
    exact (exists_on_compl (cT.union cS) Z).elim fun _ o => ⟨_, o, by simpa⟩
  have e : rk Z * v⁻¹ = w⁻¹ := by rw [r]; field_simp
  have ε : θ * |v - w| * (rk Z * v⁻¹) = θ * exc ⊤ Z := by rw [e, abs_of_nonpos (sub_nonpos.2 l)]; simp [exc, r]; field_simp
  have n {Y Y' : K.Mod Unit} (l : Y ≤ Y') : LenLe (θ * exc ⊤ Z) Y Y' := (LenLe.of_le l).mono (mul_nonneg p (exc_nonneg ..))
  refine ⟨T ∪ S, Z, ⊤, (relOfMat 1 ⊔ (⊥ : K.Mod Unit).prod (ball θ)) ⊓ (ball 0 ⊓ sub Z).prod (ball 0), by simp, o.mono (by simp), Lies.mono ⟨o.1, o.2⟩ (by simp), z,
    Class.top _, Class.inf _ (Class.sup _ (Class.relOfMat _) (by sites)) (by sites), by simpa [e], by simpa, ?_⟩
  rw [presented_unit, ε, times_top]
  have m {x y} (a : x ∈ ball 0 ⊓ sub Z) (b : y ∈ (ball θ : K.Mod Unit)) : ((relOfMat 1 ⊔ (⊥ : K.Mod Unit).prod (ball θ)) ⊓ (ball 0 ⊓ sub Z).prod (ball 0)).Rel x (x + y) :=
    ⟨mem_sup.2 ⟨Sum.elim x x, rel_relOfMat.2 (by simp), _, rel_prod.2 ⟨zero_mem _, b⟩, by ext (i | i) <;> simp⟩, rel_prod.2 ⟨a, add_mem a.1 (ball_le_ball p b)⟩⟩
  refine ⟨by simp, n fun x a => mem_map_fst.2 ⟨_, m (by simpa using a) (zero_mem _)⟩, ?_, fun i => n ((relImage_mono inf_le_left le_rfl).trans (by simp [relImage_sup_prod])),
    fun i => n ((relPreimage_mono inf_le_left le_rfl).trans (by simp [relPreimage_sup_prod]))⟩
  refine (LenLe.mk (Y := ball 0) (Z := sub Z ⊔ ball θ) (by within) (by simpa [sup_comm] using (len_target (ball 0) Z p).le)).inf_self.trans_le ?_
  rw [← inf_sup_assoc_of_le _ (ball_le_ball p)]
  intro _ k
  obtain ⟨x, a, y, b, rfl⟩ := mem_sup.1 k
  exact mem_map_snd.2 ⟨x, m a b⟩

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {α : Type} [Countable α]
  {X X' G : Space ℋ.K ℋ.Q.P} {V : α → Space ℋ.K ℋ.Q.P} {C : α → ℋ.K.Sub Unit} {R : ℋ.K.Sub Unit} {D S₀ : ℋ.K.Mod Unit} {J : α → ℋ.K.Mod Unit} {T Q : Set Site}
  {m : ℋ.Q.P → ℝ} {Λ : Option α → ℝ} {H L η κ θ c ε x v w k : ℝ}

namespace Huge.Multiplier

theorem lenLe (h : ℋ.Multiplier X X' R H η κ) : LenLe (κ * X.rank) X.lat (X'.lat ⊔ X.null X' R H) :=
  ⟨(Space.within_null le_rfl).trans_le le_sup_right, by rw [Space.null_comm, Space.sup_null h.nonneg]; exact h.fills'⟩

theorem lenShare_le (h : ℋ.Multiplier X X' R H η κ) {γ} (i : γ ∈ ℋ.means) (o : ∀ z, m z ∈ Set.Icc 0 H) :
    ∀ Y ≤ X.lat, ∀ Y' ≤ X'.lat ⊓ (Y ⊔ X.null X' R H), γ.lenShare (X'.vanish m) Y' ≤ γ.lenShare (X.vanish m) Y + 2 * η * H * X.rank := fun _ a _ b => by
  rw [h.valid.lenShare_eq, h.valid'.lenShare_eq, ← h.rank_eq]; linarith [mul_le_mul_of_nonneg_left (h.share_le i o a b) h.valid.rank_pos.le]

omit [Countable α] in
theorem lenShare_kernels (h : ℋ.Multiplier X X' R H η κ) (p : 0 ≤ η) (o : k ∈ Set.Icc 0 H) (v : ∀ i, (V i).Valid ∧ (V i).source = ⊤ ∧ Disjoint (V i).sites X.sites) (b) :
    ∀ Y ≤ X.lat, ∀ Y' ≤ X'.lat ⊓ (Y ⊔ X.null X' R H), ℋ.γ.lenShare (kernels X' V k b) Y' ≤ ℋ.γ.lenShare (kernels X V k b) Y + 2 * η * H * X.rank := fun Y l Y' l' => by
  obtain ⟨v, s, d⟩ : (b.elim 1 V).Valid ∧ (b.elim 1 V).source = ⊤ ∧ Disjoint (b.elim 1 V).sites X.sites := b.rec ⟨.one, by simp⟩ v
  have := (h.mul v d).lenShare_le γ_mem (fun _ => o) Y
  simp only [Space.null, Space.vanish, Space.lat, mul_comm (b.elim 1 V), Space.mul_source, s, inf_top_eq, top_inf_eq] at this
  refine (this l Y' l').trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h.valid.rank_pos.le ?_) (by have := h.nonneg; positivity)))
  obtain ⟨z⟩ := ℋ.γ.nonempty
  simp [← v.rank_eq z, s, exc, rk_nonneg]

set_option maxHeartbeats 600000 in
theorem sharp {n : ℕ} (h : ℋ.Multiplier X' (X * G) R H η κ) (hX : X.Valid) (g : G.IsConst) (rG : n * G.rank = 1) (dG : Disjoint X.sites G.sites)
    (cT : T.Countable) (cQ : Q.Countable) (dT : Disjoint (T ∪ Q) X'.sites) (dQ : Disjoint T Q) (hV : ∀ i, (V i).Valid ∧ (V i).source = ⊤ ∧ (V i).sites ⊆ T) (oC : ∀ i, On T (C i))
    (s : Sharp ℋ.γ (kernels X' V (k + θ)) C (Λ none) (Λ ∘ some) θ c ε x v X'.lat D S₀ J) (deep : Deep ℋ.Q.w (X'.vanish m) L w X'.lat D)
    (null : ∀ Y ≤ X'.lat, len Y S₀ ≤ L * ℋ.Q.w.lenShare (X'.vanish fun _ => H) Y + w)
    (oD : ValuedField.Lies X'.sites D) (oS : ValuedField.Lies X'.sites S₀) (oJ : ∀ i, ValuedField.Lies (T ∪ X'.sites) (J i))
    (hm : ∀ z, m z ∈ Set.Icc 0 H) (hk : k + θ ∈ Set.Icc 0 H) (hΛ : ∀ b, Λ b ∈ Set.Icc 0 L) (hc : c ∈ Set.Ioc 0 1) (p : 0 < θ) (v0 : 0 < v) (w0 : 0 < w) (η0 : 0 ≤ η)
    (κ₁ : κ * X'.rank ≤ w) (η₁ : L * (2 * η * H * X'.rank) ≤ w) :
    ∃ (W : Set Site) (D' S' J' : _), W.Countable ∧ T ∪ X.sites ⊆ W ∧ Disjoint W Q ∧ ValuedField.Lies (W \ T) D' ∧ ValuedField.Lies (W \ T) S' ∧ (∀ i, ValuedField.Lies W (J' i)) ∧
      Deep ℋ.Q.w (X.vanish m) L (n * (4 * w)) X.lat D' ∧
      Sharp ℋ.γ (kernels X V θ) C (Λ none) (Λ ∘ some) θ c (ε + 3 * (2 * w / v)) (x + 6 * (2 * w / v) / c) (n * v) (twist (-k) X.lat) (twist (-k) D') S' J' ∧
      Alike T 4 (moduleOf θ D S₀ J w) (moduleOf θ (twist (-k) D') S' J' (n * w)) := by
  have es := h.sites_eq
  rw [Space.mul_sites] at es
  have dT' := dT.mono_left le_sup_left
  have L0 := (hΛ none).1.trans (hΛ none).2
  have σ0 : 0 ≤ 2 * η * H * X'.rank := by have := h.nonneg; have := h.valid.rank_pos; positivity
  have e := mul_div_cancel₀ (2 * w) v0.ne'
  have small (b) : Λ b * (2 * η * H * X'.rank) ≤ v * (2 * w / v) := by linarith [mul_le_mul_of_nonneg_right (hΛ b).2 σ0]
  have oM : ValuedField.Lies X'.sites (X * G).lat := h.sites_eq ▸ h.valid'.lies
  have oZ : ValuedField.Lies X'.sites (X'.null (X * G) R H) := Class.sup _ (lies_twist.2 (Class.sup _ h.valid.lies oM)) (lies_sub.2 h.rel_on)
  have pad (i) := (hV i).imp_right (And.imp_right (dT'.mono_left ·))
  obtain ⟨s₁, a₁⟩ := s.carry (η := 2 * w / v) (u := w) h.lenLe.mono ⟨inf_le_left.trans_within s.within, by
      have := h.symm.lenShare_le w_mem (fun _ => ⟨h.nonneg, le_rfl⟩) ⊥ bot_le _ le_rfl
      rw [bot_sup_eq, Space.null_comm, Weight.lenShare_bot, ← h.rank_eq] at this
      linarith [null _ (inf_le_left (b := X'.null (X * G) R H)), mul_le_mul_of_nonneg_left this L0]⟩
    (.sup (Space.within_null le_rfl) (Space.within_null' le_rfl)) (B' := kernels (X * G) V (k + θ)) (fun _ => .vanish (by fun_prop) .rfl) (h.lenShare_kernels η0 hk pad)
    (by rw [Space.null_comm, h.rank_eq]; exact h.symm.lenShare_kernels η0 hk (h.sites_eq ▸ pad))
    (hΛ _).1 (small _) (fun i => ⟨(hΛ _).1, small _⟩) hc.1 hc.2 p w0 oC
    (ValuedField.Lies.compl oD dT') (ValuedField.Lies.compl oS dT') (ValuedField.Lies.compl oM dT') (ValuedField.Lies.compl oZ dT')
  replace deep := deep.carry s.le_frame (s.within.trans_le s.le) (.vanish (.of_mem hm) .rfl) (h.lenLe.mono κ₁) (Space.null_comm (X * G) X' ▸ h.symm.lenLe.mono (h.rank_eq ▸ κ₁))
    (h.lenShare_le w_mem hm) (by rw [Space.null_comm, h.rank_eq]; exact h.symm.lenShare_le w_mem hm) L0 η₁
  replace oD := (ValuedField.Lies _).inf oM (Class.sup _ oD oZ)
  replace oS := (ValuedField.Lies _).inf oM (Class.sup _ oS oZ)
  replace oJ (i) := (ValuedField.Lies _).inf (Class.inf _ (ValuedField.Lies.inr oM) (Class.sup _ (oJ i) (ValuedField.Lies.inr oZ))) (lies_sub.2 (On.inl (oC i)))
  rw [es] at dT oD oS oJ
  obtain ⟨Φ, pk, un, oΦ, eΦ⟩ := exists_isIntegral (μ := Fin n) (G := G.source) ((cT.union hX.countable).union cQ) (On.compl g.1.source_on (by clear * - dT dG; sites))
    (by rw [g.2] at rG; simpa using rG)
  obtain ⟨U, lU, cU, o⟩ := On.exists_countable oΦ
  have eM : (X * G).lat = X.lat ⊓ sub (packBase Φ) := by rw [eΦ, lat_inf_sub]; rfl
  have oB (b z) : ValuedField.Lies (T ∪ X.sites) (kernels X V (k + θ) b z) := ValuedField.Lies.vanish (ValuedField.Lies.inr hX.lies)
    (Class.sup _ (On.inr (hX.kernel_on z)) (b.rec (Class.bot _) fun i => On.inl (On.mono ((hV i).1.kernel_on z) (hV i).2.2)))
  replace oΦ : On (T ∪ X.sites)ᶜ Φ := On.mono oΦ (Set.compl_subset_compl.2 Set.subset_union_left)
  have cg {A : ℋ.Q.P → _} {m z} (a : On (T ∪ X.sites) (A z)) : (X * G).lat ⊓ vanish (X * G).lat A m z = (X * G).lat ⊓ vanish X.lat A m z := by
    have ap {Y : ℋ.K.Mod Unit} (y : ValuedField.Lies (T ∪ X.sites) Y) : Apart Y (sub (packBase Φ)) := ⟨_, y, lies_sub.2 (Class.packBase _ oΦ)⟩
    have := sup_inf_pad (ap ((lies_twist (t := m z)).2 (ValuedField.Lies.inr hX.lies))) (ap (lies_sub.2 a))
    simp only [eM, vanish, Hom.map_inf, twist_sub]; clear * - this; order
  have eK : (X * G).kernel = X.kernel := by rw [g.2]; ext : 1; simp
  replace s₁ := s₁.congr (B' := kernels X V (k + θ)) fun b z => by
    simp only [kernels, eK]; exact cg (Class.sup _ (On.inr (hX.kernel_on z)) (b.rec (Class.bot _) fun i => On.inl (On.mono ((hV i).1.kernel_on z) (hV i).2.2)))
  replace deep := deep.congr (B' := X.vanish m) inf_le_left fun z => by rw [Space.vanish, eK]; exact cg (On.inr (hX.kernel_on z))
  rw [eM] at s₁ deep a₁ oD oS oJ
  replace deep := deep.down (t := 0) pk un oΦ (fun z => ValuedField.Lies.inr (ValuedField.Lies.vanish hX.lies (hX.kernel_on z))) (cT.union hX.countable) inf_le_right inf_le_left
    (s₁.within.trans_le s₁.le) (.vanish (.of_mem hm) inf_le_left.within) L0
  obtain ⟨s₂, a₂⟩ := s₁.down (u := w) pk un (-k) (cT.union hX.countable) (T := T) (by simp) oΦ (ValuedField.Lies.inr hX.lies) oB (fun i => On.inl (oC i)) (fun _ => .vanish (by fun_prop) .rfl)
    (ValuedField.Lies.compl oD (es ▸ dT')) (ValuedField.Lies.compl oS (es ▸ dT')) (hΛ _).1 (fun _ => (hΛ _).1) hc.2 p.le w0
  have tw (Y) : twist (-k) (down Φ 0 Y) = down Φ (-k) Y := by simp [down, twist_zero]
  rw [down_inf_base pk un oΦ (ValuedField.Lies.inr hX.lies)] at deep
  simp only [twist_zero, Nat.card_eq_fintype_card, Fintype.card_fin] at deep s₂ a₂
  rw [show (fun b z => twist (-k) (kernels X V (k + θ) b z)) = kernels X V θ by ext : 2; simp [kernels]] at s₂
  have ⟨i₁, i₂, i₃⟩ : U ⊆ (T ∪ (X.sites ∪ G.sites) ∪ U) \ T ∧ X.sites ∪ G.sites ⊆ (T ∪ (X.sites ∪ G.sites) ∪ U) \ T ∧ Disjoint (T ∪ (X.sites ∪ G.sites) ∪ U) Q := by
    clear * - dT dQ lU; refine ⟨?_, ?_, ?_⟩ <;> sites
  exact ⟨_, _, _, _, (cT.union (hX.countable.union g.1.countable)).union cU, by clear * -; grind, i₃, lies_down (On.mono o i₁) (ValuedField.Lies.mono oD i₂),
    lies_down (On.mono o i₁) (ValuedField.Lies.mono oS i₂), fun i => lies_down (On.inr o) (ValuedField.Lies.inl (oJ i)), deep.mono (le_of_eq (by ring)), by rw [tw]; exact s₂,
    by rw [tw]; exact (a₁.trans a₂ cT).mono (by rw [e]; field_simp; norm_num)⟩

end Huge.Multiplier
end RankTwoForms.Heights
