import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.RoundAgreement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.StrongComparison

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Maass Summit.Prime.Strong Yoneda
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Fibres.Finer.FibreRefinement (AgreeOnGerms IsBoundedField AllFit germWindow)

local notation "Cvx" => Grand.Limit.IsConvex

section
open Strong.Layout (edge edge_spec)
variable {B : Ground} [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {K : Type} [OpField K] (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) (m : ℕ)

theorem exists_loc_moved (J : Site ↪ Site) : ∃ θ : Op (c.Λ m).L →+* _, (h.loc c m).comp (moved h J) = θ.comp (h.loc c m) := by
  let E : Site ↪ Site := TestsBoundedBy.halves.symm.toEmbedding.trans ((J.sumMap (.refl _)).trans TestsBoundedBy.halves.toEmbedding)
  refine ⟨moveHom E, RingHom.ext fun x => ?_⟩
  obtain ⟨⟨U, few, a⟩, V, count, b⟩ := And.intro (exists_lies x.1) (exists_lies (h.loc c m x))
  obtain ⟨g, e⟩ := Site.exists_extend (few.union (count.preimage even.injective)) J.injective.injOn
  refine (congrArg (c.loc m) (move_eq J a (e · <| .inl ·))).trans (((h.mem_ring.1 x.2).loc_smul g).trans (move_eq E b fun t k => ?_).symm)
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t
  · rw [TestsBoundedBy.spare_even, e t (.inr k)]; simp [E, even]
  rw [TestsBoundedBy.spare_odd]; simp [E, odd]

theorem rep_plain {T U} (Λ : Strong.Layout T U) (x : c.IsSub U (⊥ : c.Sub)) (y : c.IsSub U (⊤ : c.Sub)) (φ : Op (c.Λ m).L →+* K) :
    letI ρ := Λ.rep (m := m) h x y bot_le φ; ρ.bot = ⊥ ∧ ρ.top = ⊤ ∧ ∃ θ : _ →+* K, ρ.ψ = θ.comp (h.loc c m) := by
  obtain ⟨θ, e⟩ := exists_loc_moved h c m Λ.first
  have zero : edge m x = 0 := zero_dvd_iff.1 (dvd_of_le (mul_zero 0) (by simp [edge_spec]))
  have one : edge m y ∣ 1 := dvd_of_le (edge_spec m y).1 (by simp [edge_spec])
  have bot {z : K} (e : z = 0) : QuaternionForms.img z = ⊥ := bot_unique fun v k => by simpa [e] using QuaternionForms.mem_img.1 k
  have top {z : K} (e : z ∣ 1) : QuaternionForms.img z = ⊤ := top_unique fun v _ => QuaternionForms.mem_img.2 (e.trans (one_dvd v))
  refine ⟨bot (by rw [zero, _root_.map_zero, _root_.map_zero]), top (by obtain ⟨t, k⟩ := one; exact ⟨φ (od t), by rw [← _root_.map_mul, ← _root_.map_mul, ← k, _root_.map_one, _root_.map_one]⟩),
    φ.comp ((moveHom Λ.back).comp θ), ?_⟩
  change φ.comp (Λ.ψ h c m) = _
  rw [Strong.Layout.ψ, e]; rfl

end

variable {𝔽 P : Type} [OpField 𝔽] [Limit.Divisors P] {d n : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} [Consts 𝕐.C 𝔽] [Serves 𝕐.C 𝔽] {𝕊 : Exchange 𝕐.C 𝔽}
  {𝕋 : NearSectionPair H 𝕊} {B : Ground} {A A' : B.Tame tripleUltrafilter} {o : Deg H}

structure AgreeOver (N : Sites 𝕋 A) (o : Deg H) (Θ : Ray 𝕐 H n) (A' : B.Tame tripleUltrafilter) (c : Bool → B.Cell tripleUltrafilter) : Prop where
  plane : ∃ (Ω : Type) (_ : OpField Ω) (φ : 𝔽 →ₒ Ω) (Γ : Yoneda.Plane 𝕊 φ 𝕋.reserved) (𝓢 : Subring (Up Γ.E)) (loc : 𝓢 →+* N.splits.ring) (cost : ℝ),
    AgreeOnGerms o Γ N loc c Θ.D Θ.𝔹.h cost ∧ IsBoundedField Γ N loc A' ∧ Γ.HasPencils
  clears : 𝕋.Clears
  fits : AllFit o 𝕋 ∧ 𝕏.IsBig H ∧ Cvx o.1
  eff (w : ℕ) : ∃ k : ℕ, 𝕏.Effective (k • 𝕋.deg 1 - w • Θ.Φ).1
  axes : ∃ y, Products.Lat.Divides 𝕐 y Θ.𝔹.h (d • Θ.𝔹.h.1) ∧ ∀ i, Θ.𝔹.x i = 𝕐.all.of Θ.𝔹.h (y i)

omit [NeZero d] in
theorem act_within {N : Sites 𝕋 A} (within : N.Within A') {M : 𝕐.Mod H} {L : Model.Over.Flat fun _ => M} {k : Deg H → ℕ} (R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (k a)) {a b s}
    (m : Joins a b s) (r c) : (Sites.inner R).farMat a b s r c ∈ A'.ι.toRingHom.range := by
  rw [Sites.farMat_eq m, NearSectionPair.sec_eq _ _ (m.isFree 𝕋 o)]; simp only [Matrix.mul_apply]
  exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (Subring.sum_mem _ fun i _ => Subring.mul_mem _ (within.const _)
    (Link.tame_mat (N := within.link) (R a m.1).1.1 (R b m.2).1.1 _ (R a m.1).generates (R b m.2).generates i j)) (within.const _)

open FormsAsCovers.Labels in
set_option maxHeartbeats 1600000 in
theorem eventually_agreeing (d K : ℕ) [NeZero d] (wide : Generic.reach d ≤ K + 2 * d + 2) {C : ℝ} (C0 : 0 ≤ C) : ∀ᶠ n : ℕ in atTop, ∃ (W₀ : ℕ) (E : ℝ), ∀ [NeZero n] {B : Ground}
    {𝔽 P ι : Type} [OpField 𝔽] [Limit.Divisors P] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} [Generic.HasStandard (𝕏.self.all.axes H)] [Generic.HasStandard (𝕐.all.axes H)]
    [Consts 𝕐.C 𝔽] [Serves 𝕐.C 𝔽] {𝕊 : Exchange 𝕐.C 𝔽} {𝕋 : NearSectionPair H 𝕊} {A A' : B.Tame tripleUltrafilter} {N : Sites 𝕋 A} {M : 𝕐.Mod H} {flat : Model.Over.Flat fun _ => M} {o : Deg H} {k : Deg H → ℕ}
    {R : ∀ a : Deg H, Cvx a.1 → N.Row flat (a + o) (k a)} [Fintype ι] [DecidableEq ι] {𝔸 : ι → Window 𝕏.self H d} {Q : Inner 𝕐 H A} {g : ι → Deg H}
    {F : Q.Folding fun l : Finset (Fin (d + 1)) × ι => g l.2 + l.1.card • (𝔸 l.2).h} {p : Q.Poles N.splits} {f f₀} {Θ : Ray 𝕏.self H n} [Algebra ℚ (Op A.L)] [Algebra ℚ (Op A'.L)]
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {W} {l L ε : ℝ} (S : (F.under (.root 𝕐)).Term (p.under (.root 𝕐)) ((Sites.inner R).under (.root 𝕐)) f₀ Θ W)
    (π : (Sites.inner R).Map Q) (Ξ : Θ.Above 𝕐) {c : Bool → B.Cell tripleUltrafilter} {O : ∀ b, CellChoice f₀ (c b)} (μ : ∀ b, (O b).StrongRankData K Θ.D C l L ε Θ.Φ)
    (ρ : ∀ b, (S.weak (O b)).FiniteModuleReading (K + 2 * d + 2)) {φ : Op A'.L →ₒ Op A.L} {T z}, AgreeOver N o Ξ.ray A' c → Model.Over.IsTaut M → Model.Over.IsRegular M →
    (Sites.inner R).IsReady N.splits f Ξ.ray → (∀ x, f x ∈ B.consts) → W₀ ≤ W → S.π.app = π.app → (∀ x, A.ι (φ x) = A'.ι x) → F.IsOver π φ 1 → z ∈ Set.range φ → S.tuple.IsKernel T z →
    F.Cuts p T z → ε ∈ Set.Ioc 0 1 → 0 ≤ l → letI t (b) := (μ b).τ (-1) ((ρ b).mod (S.sub (O b) ((c b).space (A.ι z))) (S.sub (O b) ⊥))
    |t true - t false| ≤ E * (S.tuple.irr z.ker + S.tuple.irr ⊤ + ε) := by
  filter_upwards [eventually_strong_comparison d K wide C0, Generic.eventually_isLong (r := d) (d + 2)] with n tie long
  obtain ⟨W₀, j, C', tie⟩ := tie (germWindow d n)
  refine ⟨W₀ + (n + (K + 2 * d + 2)), C' + C * (CellChoice.loss d K * (n * (d + 2)) + 1), ?_⟩
  intro _ B 𝔽 P ι _ _ 𝕏 𝕐 H _ _ _ _ 𝕊 𝕋 A A' N M flat o k R _ _ 𝔸 Q g F p f f₀ Θ _ _ _ W l L ε S π Ξ c O μ ρ φ T z agree taut reg ready mem large same val one low kernel cuts small l0
  obtain ⟨⟨_, _, _, Γ, _, loc, cost, germs, field, pencils⟩, clears, ⟨fits, big, start⟩, eff, y, div, axes⟩ := agree
  obtain ⟨Λ⟩ := nonempty_sheafLayout (U := ∅) ((Sites.inner R).twist S.cv) ((B.countable.mono Set.subset_union_left).union kernel.1) Set.countable_empty (Set.disjoint_empty _) Set.subset_union_left
  obtain ⟨δ, good⟩ := exists_descent (φ := φ.toRingHom) (ready.twist S.cv) Λ.J φ.injective fun m r c =>
    (act_within field.within R (m.twist S.cv) r c).imp fun _ e => A.ι.injective ((val _).trans e)
  have O' (b) := (CellChoice.nonempty (c := c b) mem).some
  have off : .range Λ.fresh ⊆ (N.site '' .range Λ.J)ᶜ := by
    rintro _ ⟨t, rfl⟩ ⟨_, ⟨s, rfl⟩, e⟩
    replace e := (Λ.site s).symm.trans e
    by_cases m : t ∈ B.rows ∪ T
    exacts [(Λ.off _).1 (e.trans (Λ.exists_fresh.choose_spec.1 t m) ▸ m), TestsBoundedBy.even_ne_odd _ _ (Λ.w.injective (e.trans (Λ.exists_fresh.choose_spec.2 t m)))]
  have round : S.IsRound δ Ξ ready O' j (germWindow d n) ε (l / CellChoice.unit d n K C) 1 (l / CellChoice.unit d n K C * Fibres.Finer.FibreRefinement.agreementCostConst d n cost) 0 := fun _ cv G eq =>
    germs.round field pencils clears fits big start long eff div axes taut reg R (D := (· + S.o)) (fun _ => rfl) S.cv (ready.twist S.cv) (freshOf N.splits Λ) rfl
      (fun t m => Λ.exists_fresh.choose_spec.1 t (.inl m)) off (i := φ.toRingHom) val δ O' cv le_rfl ε (div_nonneg l0 (CellChoice.unit_pos C0).le) G
        fun b m => by rw [eq]; exact rep_plain ..
  have i₁ := kernel.irr_nonneg' N.splits (c true); have i₀ := S.tuple.kernel_zero.irr_nonneg' N.splits (c true); have ε0 := small.1
  rw [Tuple.ker_zero'] at i₀
  refine le_mul_of_gt fun η lt => ?_
  obtain ⟨_, first⟩ := tie S π Ξ ready O' μ ρ round (fun _ => ⟨by simp, by simp, by simp +contextual, fun _ _ _ a b _ => by simpa using add_nonneg a.le b⟩) (le_self_add.trans large) same good kernel cuts one
    (fun i r c => by
      obtain ⟨⟨z, rfl⟩, x, e⟩ := And.intro low (one i r c)
      exact ⟨z * x, by rw [_root_.map_mul, e, one_smul, Matrix.smul_mul]; rfl⟩) small l0 ⟨zero_le_one, le_rfl⟩ lt (-1)
  have second := Term.close .bot (kernel.cellKoszulLength_bot_eq_irr_ker N.splits (c false)).1 (μ false) (ρ false) (le_add_self.trans large) bot_le
  have : 0 ≤ CellChoice.loss d K := zero_le_one.trans CellChoice.one_le_loss
  replace second := second.trans (show _ ≤ C * (CellChoice.loss d K * (n * ((d + 2) * η)) + η * 1) by
    grw [(kernel.cellKoszulLength_bot_eq_irr_ker N.splits (c false)).2, excess_le_rk₂, rk_le_one]; gcongr <;> linarith only [lt, i₀, i₁, ε0])
  have last {a b v U x y : ℝ} (p : |a + (1 * v + U * 0)| ≤ x) (q : |v + b| ≤ y) : |a - b| ≤ x + y := by rw [abs_le] at p q ⊢; constructor <;> linarith only [p.1, p.2, q.1, q.2]
  exact (last first second).trans_eq (by ring)

end FormsAsCovers.Summit.Prime.Inner.Folding
