import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.RuzsaNewtonInequalities
import Gln.GaussianModel.RankTwo.Points.Skew.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedLatticeSections
import Gln.GaussianModel.MaassForms.Variety.Cut.Defs

namespace RankTwoForms.Component.Ruzsa
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Points Filter Finset

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {w : Weight Q.P}
  {N A C : Ω.Sub Unit} {Y : Samp K Q.P} {s : Multiset Member} {j : ℕ} {ε η : ℝ} {P : Type}

def Constant (X : Samp K P) : Prop := ∃ r > 0, ∀ z, X.rank z = r

def Widens (w : Weight P) (X V : Samp K P) (t ε : ℝ) : Prop := ∀ ⦃Z θ μ ν⦄, Constant Z → 0 < θ → 0 ≤ μ → 0 ≤ ν →
  Z.BalancedAt w θ ε μ → (Z * V).BalancedAt w θ ε ν → (X * Z).BalancedAt w θ (4 * ε) (μ + t * ν)

theorem exists_values_avoiding_sites (n : S.const N) (e : Q.Evaluates w (sysOver S f (sys N A)) Y) {r : ℝ} (p : 0 < r) (h : ∀ z, Y.rank z = r) {T : Set Site} (c : T.Countable)
    (on : On Tᶜ N) (oa : On Tᶜ A) : ∃ X : AmbientSystem K Q.P, X.Valid ∧ Disjoint T X.sites ∧ X.IsPlainLatticeOf Y ∧ X.lat = lat (f (S.const.toLin N)) ∧ X.rank = r ∧
      Q.Values w (fnOver S f A) X.kernel := by
  rw [sysOver_sys, fnOver_const S f n, Sample.evaluates_iff] at e
  obtain ⟨B, _, v, rfl⟩ := e
  obtain ⟨U, u, cu, on⟩ := On.exists_countable (f.on (S.const.toLin.on n on))
  obtain ⟨U', u', cu', oa⟩ := On.exists_countable ((fnEmb S f).on oa)
  generalize f (S.const.toLin N) = N at *
  obtain ⟨R, cr, rn, rb⟩ := exists_common_sites N B
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint (cu.union cu') cr c (by sites)
  have en : perm g N = N := On.fixed on fun _ h => fix _ (.inl h)
  have ea : perm g (fnOver S f A) = fnOver S f A := On.fixed oa fun _ h => fix _ (.inr h)
  rw [← sampled_perm g, en] at h ⊢
  have x : AmbientSystem.Valid ⟨g '' R, lat N, fun z => perm g (B z), r⟩ :=
    ⟨cr.image g, lies_lat.2 (en ▸ On.image rn g), fun z => On.image (rb z) g, by simp, by simpa using h, p⟩
  exact ⟨_, x, d, x.is_plain rfl, rfl, rfl, ea ▸ v.copy g⟩

omit [Complete Ω] in
theorem fill_prod (S : GenericSurface Ω) (s) : (S.prod s).fill S.const = S.prod s := by
  have top : (S.prod s).source = ⊤ := eq_of_le_of_rk_le le_top (le_of_le_of_eq (by simp) (S.size_prod (s := s)).symm)
  have := (Classical.epsilon_spec (p := fun Z : Ω.Sub Unit => S.const Z ∧ IsCompl ⊤ Z) ⟨⊥, Class.bot _, isCompl_top_bot⟩).2.disjoint
  simpa only [Sys.fill, top, top_disjoint.1 this, top_inf_eq, sup_bot_eq] using (S.prod s).sys_source

theorem widens_of_isCut (g : Q.IsGeneric w) {J : Fin j → Ω.Sub Unit} (knife : Knife S.const (S.prod s) J) (cut : IsCut S.const J (η * exc N A) C N A)
    (n : S.const N) (pos : 0 < exc N A) (e : Q.Evaluates w (sysOver S f (sys N A)) Y) (rank : ∀ z, Y.rank z = exc N A) (small : η ≤ ε * (j * (S.prod s).rank))
    (gen : ∀ B, Q.Values w (fnOver S f A) B → (1 - 2 * ε) * exc N A ≤ w.share (fun z => red (B z)) (red (f (S.const.toLin C)))) :
    Widens w Y (Q.plain s) (j * (S.prod s).rank) ε := by
  rintro Z' θ μ ν ⟨r, r0, level⟩ p m0 n0 lo wide
  have := g.isMean; have v0 := (S.over_prod s).pos
  obtain ⟨R, const, le, indep, sum⟩ := cut.rel
  obtain ⟨D, first, anti, kd, cd, dn, dr, ind⟩ : ∃ D : ℕ → Ω.Sub Unit, D 0 = N ∧ (∀ l, D (l + 1) ≤ D l) ∧ (∀ l, S.const (D l)) ∧ (∀ l, C ≤ D l) ∧
      (∀ l, D l ≤ N) ∧ (∀ l : Fin j, D (l + 1) ≤ R l) ∧ ∀ l : Fin j, Indep (D l) (J l) := by
    refine ⟨fun l => N ⊓ (univ.filter (·.1 < l)).inf R, by simp, fun l => inf_le_inf_left _ (inf_mono (by grind)),
      fun l => Class.inf _ n (inf_induction (Class.top _) (fun _ a _ b => Class.inf _ a b) fun m _ => const m),
      fun l => le_inf cut.le (Finset.le_inf fun m _ => le m), fun _ => inf_le_left, fun l => inf_le_right.trans (inf_le (by simp)), fun l => ?_⟩
    have : Indep ((univ.filter (·.1 < l.1)).inf R) (J l) :=
      inf_induction (p := (Indep · (J l))) (by sites) (fun _ _ _ _ => by sites) fun m h => indep m l (by grind)
    beta_reduce; sites [cut.source l]
  have (l : Fin j) : ∃ T : Set Site, T.Countable ∧ On T (J l) ∧ On Tᶜ (D l) ∧ On Tᶜ (N.prod A) := by
    obtain ⟨U, a, b⟩ := ind l; obtain ⟨U', a', b'⟩ : Indep (N.prod A) (J l) := by sites [cut.source l, cut.kernel l]
    obtain ⟨T, _, c, o⟩ := On.exists_countable (On.inter b b')
    exact ⟨T, c, o, by sites, by sites⟩
  choose T cT oj od on using this
  have on : On (⋃ l, T l)ᶜ (N.prod A) := by
    simpa using inf_induction (s := univ) (p := fun T : Set Site => On T (N.prod A)) (on_univ _) (fun _ a _ b => On.inter a b) fun l _ => on l
  obtain ⟨X, x, dx, is, lx, rx, vx⟩ := exists_values_avoiding_sites n e pos rank (Set.countable_iUnion cT) (by simpa using Class.map _ (f := .fst) on)
    (by simpa using Class.map _ (f := .snd) on)
  let M (l : ℕ) := lat (f (S.const.toLin (D l)))
  have mono {C D : Ω.Sub Unit} (c : S.const C) (d : S.const D) (l : C ≤ D) := lat_mono (f.mono (S.const.toLin.mono c d l))
  have top (l) : M l ≤ X.lat := lx ▸ mono (kd l) n (dn l)
  obtain ⟨U, cU, oU⟩ := exists_lies_family M
  obtain ⟨Z, z, dz, is'⟩ := AmbientSystem.exists_plain r0 level (x.countable.union (cU.union (Set.countable_iUnion cT)))
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at dx dz
  have blades (l : ℕ) (h : l < j) : ∃ V : AmbientSystem K Q.P, (V.Valid ∧ Disjoint (X * Z).sites V.sites ∧ V.lat = 1 ∧ V.rank = (S.prod s).rank ∧ Lies V.sitesᶜ (M l) ∧
      (Z * V).Low w θ ν ε) ∧ (X * V).share w (fun _ => θ) (M (l + 1)) ≤ θ * exc (R ⟨l, h⟩) (A ⊔ J ⟨l, h⟩) / (exc N A * (S.prod s).rank) := by
    lift l to Fin j using h
    have o := oj l; have d := dx l; have d' := dz.2.2 l
    obtain ⟨U, u, c, m⟩ := On.exists_countable (f.on (S.const.toLin.on (kd l) (od l)))
    obtain ⟨V, v, dv, i, lv, rv, vv⟩ := exists_values_avoiding_sites (A := J l) (Class.top _) (by rw [knife.copy, fill_prod]; exact Q.evaluates_plain w s) v0 (by simp [S.rank_prod])
      ((x.countable.union z.countable).union c) (Class.top _) (by sites)
    have ⟨d₁, d₂⟩ := Set.disjoint_union_left.1 dv; have d₃ := (Set.disjoint_union_left.1 d₁).2
    have lv : V.lat = 1 := by simpa using lv
    refine ⟨V, ⟨v, d₁, lv, rv, lies_lat.2 (On.compl m d₂.symm), ?_⟩, ?_⟩
    · rw [(is'.mul z i v d₃).low_iff w (z.mul v d₃) p, mul_assoc]; exact wide
    rw [AmbientSystem.share, AmbientSystem.mul_lat, lv, mul_one, AmbientSystem.mul_rank, rx, rv]
    grw [w.lenShare_vanish_le (top _) _ (fun _ => le_rfl) p.le (by simp [M]), span_lat, ← dr l]
    rw [show w.share (X * V).kernel _ = _ from g.share_eq (vx.sup vv) _, ← fnOver_const S f (kd _)]
    simp [← fnEmb_apply, ← Hom.map_sup]
  have : Nonempty (AmbientSystem K Q.P) := ⟨X⟩
  choose! V v err using blades
  have main := x.newton w z dz.1 ((is'.low_iff w z p).2 ((mul_assoc ..).trans_le lo)) (σ := (1 - 2 * ε) * θ) p m0 n0 v0.le j V M
    (fun l => mono (kd _) (kd l) (anti l)) (fun l _ => ⟨top l, Lies.compl (oU l) dz.2.1.symm, by
      have i : w.lenShare (vanish (ball 0) X.kernel fun _ => θ) (lat (f (S.const.toLin C))) ≤ w.lenShare (vanish X.lat X.kernel fun _ => θ) (M l) :=
        w.lenShare_mono (fun _ => vanish_mono (by simp [lx]) (fun _ => le_rfl) fun _ => le_rfl) (mono cut.const (kd l) (cd l)) (by within_all [top l])
      grw [AmbientSystem.share, rx, le_div_iff₀ pos, ← i, ← w.mul_shareAt .., w.shareAt_ball, ← w.share_red_le_excMod θ _ _, ← gen _ vx]
      apply le_of_eq; ring⟩) v
  rw [sum_range] at main
  grw [sum_le_sum fun (l : Fin j) _ => err l l.2, ← sum_div, ← mul_sum, sum, small] at main
  rw [Samp.BalancedAt, ← mul_assoc, ← (is.mul x is' z dz.1).low_iff w (x.mul z dz.1) p, AmbientSystem.Low, AmbientSystem.mul_lat]
  rw [show M 0 = X.lat by rw [lx, ← first]] at main
  have e0 : 0 ≤ μ * ε * θ := by
    have := (w.lengthDeficit_nonneg ..).trans ((z.low_iff w p.le).1 ((is'.low_iff w z p).2 ((mul_assoc ..).trans_le lo)))
    linarith [nonneg_of_mul_nonneg_left this z.pos]
  have : (S.prod s).rank * ν * (θ * (ε * (j * (S.prod s).rank) * exc N A) / (exc N A * (S.prod s).rank)) = ν * θ * ε * j * (S.prod s).rank := by field_simp
  linarith

theorem widens (g : Q.IsGeneric w) (keep : Q.KeepsShares w) {C X : Sys Ω} (x : X.Over S.const ⊤) (cut : Sys.IsCut S.const (S.prod s) j η C X) (e : 0 < ε)
    (share : 1 - ε ≤ C.rank / X.rank) (small : η ≤ ε * (j * (S.prod s).rank)) :
    ∀ᶠ σ in atTop, ∀ Y, (Q.near σ).Evaluates w (sysOver S (nearEmb S f σ) X) Y → (∀ z, Y.rank z = X.rank) →
      Widens w Y ((Q.near σ).plain s) (j * (S.prod s).rank) ε := by
  obtain ⟨J, C, N, A, knife, cut, rfl, rfl⟩ := cut
  obtain ⟨n, -, pos⟩ := Sys.over_sys.1 x
  simp only [Sys.rank_sys, le_div_iff₀ pos] at share ⊢
  filter_upwards [keep cut.const A _ (mul_pos e pos)] with σ h Y ev rank
  exact widens_of_isCut (Q := Q.near σ) (g.twist (.act S (.of 1 σ))) knife cut n pos ev rank small fun B b => by linarith [h B b]

end RankTwoForms.Component.Ruzsa
