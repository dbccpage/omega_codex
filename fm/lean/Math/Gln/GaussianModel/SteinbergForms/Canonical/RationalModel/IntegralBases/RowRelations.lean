import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.IntegralBases.RelationCount
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Lattices

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {σ : Scales} {α : Type} [Fintype α]
  {S U V : Set Site} {θ γ ε c e k : ℝ} {v : Width} {I : Y.Pt → K.Mod α}

section
open Cover.Rational
variable {k k₀ : SubField K} {β : Type} [Finite β]
omit [SteinbergRankThree.Datum]

theorem exists_compl_map (h : Split k k₀) {Z : K.Sub β} (x : k Z) (f : Mat β α) : ∃ C, k C ∧ IsCompl ((red Z).map f) (red C) := by
  obtain ⟨_, m, i⟩ := (h.rich.range h.emb).exists_isCompl (Class.map (f := f) _ (h.rich.value_mem_overfield h.extends (fun _ _ _ => h.emb.range_self) trivial (h.le_old x)))
  obtain ⟨C, c, rfl⟩ := (PartialFieldEmb.range_apply _).1 m
  exact ⟨C, h.le c, i⟩

theorem exists_compl (h : Split k k₀) {Z : K.Sub α} (x : k Z) : ∃ C, k C ∧ IsCompl Z C ∧ lat Z ⊔ lat C = ball 0 := by
  obtain ⟨C, c, i⟩ := exists_compl_map h x (1 : Mat α α)
  rw [Lin.Sub.map_one] at i
  exact ⟨C, c, isCompl_of_red i, by rw [← lat_sup (red_sup_of_disjoint i.1), (isCompl_of_red i).sup_eq_top, lat_top]⟩

theorem exists_rational_summand (h : Ground k k₀) {N : K.Mod α} {s} (x : Spanned k N) (l : ball θ ≤ N) (p : 0 ≤ s) :
    ∃ Z, k Z ∧ twist s (lat Z) ≤ N ∧ s * exc ⊤ Z ≤ len (ball 0) N := by
  obtain ⟨κ, _, b, m, e⟩ := (x.twist h (-s)).inf h (h.lat (Class.top _))
  let _ := Fintype.ofFinite κ
  rw [lat_top] at e
  have i := e.trans_le inf_le_right
  obtain ⟨G, g, c⟩ := exists_compl_map h.toSplit m .snd
  rw [← fib_lat_map, ← act_ball_eq_map i] at c
  obtain ⟨C, kC, d, top⟩ := exists_compl h.toSplit (Class.HasMap.preimage m g)
  obtain ⟨T, all, t⟩ := exists_lift (Y := b.act (ball 0) ⊔ lat G) (c.sup_eq_top.ge.trans (sup_le (fib.mono le_sup_left) ((fib_lat G).ge.trans (fib.mono le_sup_right))))
  obtain rfl := eq_of_le_of_red_le le_top (le_top.trans t.ge)
  grw [← top, act_sup, lat_le_sub (b.preimage G), act_sub, Lin.Map.image_le_iff.2 le_rfl, lat_le_sub G, sup_right_comm, sup_idem, lat_top] at all
  refine ⟨b.image C, Class.HasMap.image m kC, ?_, le_trans (mul_le_mul_of_nonneg_left ?_ p) (by simpa using mul_excess_lead_le (ball 0) N p (torsion le_rfl l))⟩
  · have z : G ⊓ b.image C = ⊥ := by rw [inf_comm, ← b.image_inf_preimage, d.symm.inf_eq_bot, b.image_bot]
    grw [lat, all, inf_comm, sup_comm, sup_inf_assoc_of_le _ (by grw [lat_le_sub, act_sub]), ← Hom.map_inf, z, lat_le_ball, e, inf_le_left]; simp
  have a := (rk_mono (span.mono all)).trans (by simpa using rk_sup_le G (b.image C) : _ ≤ rk G + rk (b.image C))
  have b := rk_add_of_isCompl c
  simp [e, excess_of_ge₂, lead] at a b ⊢; linarith
end

def cost (θ k : ℝ) (I : Y.Pt → K.Mod α) (N : K.Mod α) : ℝ := dep θ (ball 0) N + k * Y.gauss.mean fun y => dep θ N (I y)

theorem Relations.cost_one_sub_mul_colength_le (h : Relations S θ γ c e I) (s : S.Countable) (o : ∀ y, Lies S (I y)) (k₀ : 0 ≤ k) (ε₀ : 0 < ε) :
    ∃ R, Set.Countable R ∧ Disjoint R S ∧ ∃ δ > 0, ∀ N ≤ ball 0, Lies Rᶜ N → (∀ M ≤ ball 0, cost θ k I N ≤ cost θ k I M + δ) → (1 - γ) * cost θ k I N ≤ c + k * e + ε := by
  obtain ⟨ν, ν₀, W, oW, rW, M, le, a, b⟩ := h
  obtain ⟨C, oC, top, d⟩ := exists_integral_compl_off le_top s oW (Class.top _)
  obtain ⟨R, lR, cR, oW⟩ := On.exists_countable oW
  obtain ⟨T, lT, cT, oC⟩ := On.exists_countable oC
  refine ⟨T, cT, by sites, ν * ε, by positivity, fun N i oN best => le_of_mul_le_mul_left ?_ ν₀⟩
  have iW : (lat W).pow α ≤ ball 0 := by grw [lat_le_ball, ball_pow]
  have x : cost θ k I (M ⊔ N ⊓ (sub C).pow α) ≤ ν * (c + k * e) + rk C * cost θ k I N := by
    have y := Y.gauss.mean.mono fun y => (dep_sup_le (θ := θ) (le.trans iW) (N ⊓ (sub C).pow α) (I y)).trans_eq (congrArg _ (dep_inf_pow oC))
    have z := (dep_sup_le (θ := θ) iW (ball 0 ⊓ (sub C).pow α) (M ⊔ N ⊓ (sub C).pow α)).trans (add_le_add (dep_mono le_rfl le_sup_left) (dep_mono le_rfl le_sup_right))
    have q := dep_smul_le (θ := θ) (N := N) (lat_le_ball C) le_rfl (fibreRank_lat C).le
    rw [lat_smul, lat_smul] at q
    rw [show (lat W).pow α ⊔ ball 0 ⊓ (sub C).pow α = ball 0 by
      rw [← ball_pow, ← pow_inf, inf_comm, ← lat, ← pow_sup, ← lat_sup (red_sup_of_disjoint d), top]; simp] at z
    rw [Weight.map_add, Weight.const_mul] at y
    unfold cost; linear_combination z + q + a + k * (y + b)
  have r := RankLattice.rk_sup_add_inf W C
  simp only [top, (disjoint_of_red d).eq_bot, rk_top, rk_bot, Nat.card_unique, Nat.cast_one] at r
  have : 0 ≤ cost θ k I N := add_nonneg (dep_nonneg ..) (mul_nonneg k₀ (Y.gauss.mean.nonneg fun _ => dep_nonneg ..))
  linear_combination best _ (sup_le (le.trans iW) (inf_le_of_left_le (b := (sub C).pow α) i)) + x + cost θ k I N * (rW - r)

variable (Q : Common fun _ : Unit => σ.chart Y)

theorem exists_excess_le_dep {B : Y.Pt → K.Sub (α ⊕ Unit)} {A : Y.Pt → K.Sub Unit} {s} (h : Relations (U ∪ V) θ γ c e fun y => (ball θ ⊔ sub (B y)).comap .inl ⊔ (sub (A y)).pow α)
    (mB : Q.Mem fun _ => B) (mA : Q.Mem fun _ => A) (u : (U ∪ V).Countable) (d : Disjoint U V) (oB : ∀ y, On U (B y)) (oA : ∀ y, On V (A y)) (θ₀ : 0 ≤ θ) (k₀ : 0 < k)
    (s₀ : 0 ≤ s) (ε₀ : 0 < ε) : ∃ N Z, Q.k Z ∧ twist s (lat (Q.emb () Z)) ≤ ball θ ⊔ N ∧ s * exc ⊤ Z ≤ dep θ (ball 0) N ∧
      (1 - γ) * cost θ k (fun y => (ball θ ⊔ sub (B y)).comap .inl ⊔ (sub (A y)).pow α) N ≤ c + k * e + ε := by
  obtain ⟨R, cR, dR, δ, δ₀, h⟩ := h.cost_one_sub_mul_colength_le u (by sites) k₀.le ε₀
  have rat {a} [Finite a] t : Cover.Rational.Spanned Q.k (ball t : Q.F.Mod a) := by simpa using (Q.ground.lat (ι := a) (Class.top _)).twist Q.ground t
  obtain ⟨N, mem, sp, oN, opt⟩ := Q.exists_optimal (mB.sup (mA.pow _)) .inl (Z := ball θ) (lo := ball θ) (hi := ball 0) θ ⟨le_rfl, by gcongr; linarith⟩ (by gcongr) (by within)
    (by gcongr; linarith) (by simp) k₀ δ₀ u cR dR (by sites) ⟨rat _, rat _, rat _⟩
  obtain ⟨Z, kZ, a, b⟩ := exists_rational_summand Q.ground sp mem.1 s₀
  replace opt := opt ()
  simp only [IsScalingEmbedding.mod_ball, div_one] at opt
  have e {M : K.Mod α} (i : M ≤ ball 0) y : len M ((ball θ ⊔ sub (B y ⊔ (A y).pow _)).comap .inl) = dep θ M ((ball θ ⊔ sub (B y)).comap .inl ⊔ (sub (A y)).pow α) := by
    have j : (Lin.Map.ofMat .inl : K.Map α (α ⊕ Unit)).act (ball 0) ≤ ball 0 := by simp
    rw [dep_eq i, ← sup_assoc (ball θ), sup_eq_right.2 (show ball θ ≤ (ball θ ⊔ sub (B y)).comap .inl from (ball_le_comap ..).trans (comap_mono _ le_sup_left)), ← preact_mat, ← preact_mat, ← Lax.map_pow,
      len_preact_sup (L := U) _ j i le_sup_left (by sites) (Class.HasMap.ofMat _), len_image _ _ _ (torsion (θ := θ) ((act_mono _ i).trans j) (by order)), Hom.map_sup, sup_assoc]
  refine ⟨Q.mod () N, Z, kZ, le_sup_of_le_right (by simpa using (Q.mod ()).mono a), b.trans_eq ?_, h _ opt.mem.2 (by simpa) fun M i => ?_⟩
  · simpa [dep, opt.mem.1] using ((Q.scales ()).len_mod (ball 0) N (torsion le_rfl mem.1)).symm
  have j := sup_le (ball_le_ball θ₀) i
  have x := opt.max _ ⟨le_sup_left, j⟩
  have y := dep_split (θ := θ) i i ⊥; have z := dep_split (θ := θ) opt.mem.2 opt.mem.2 ⊥
  simp only [score, e j, e opt.mem.2, dep_ball_sup θ₀] at x
  rw [dep_eq i] at y; rw [dep_eq opt.mem.2] at z; rw [sup_comm _ M, len_sup] at x
  simp only [sup_bot_eq] at y z
  unfold cost; linarith

theorem Wide.rational (W : Wide X σ.div) (packs : X.Packs σ.div) (boxed : X.Boxed) (tells : ∀ {a : Type} [Finite a] {B : Y.Pt → K.Sub a}, Q.Mem (fun _ => B) → X.Tells B)
    (v₀ : v.Pos) (w) (ε₀ : 0 < ε) : ∃ η > 0, ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ θ ≥ 1, ∀ s ≥ 0, ∀ T ∈ X.V.frames, T.width = (fun _ => δ) → ∀ {α : Type} [Fintype α] {U r H} {N : K.Mod α},
      Kernel σ U (s + θ) η v w r H N → Q.NearMap η (fun _ => r) → Disjoint (Y.sites ∪ U) T.sites → ∃ L : Set Site, L.Countable ∧ Disjoint L T.sites ∧ ∀ᶠ β in X.G.thin,
        ∀ {V φ}, Based T V φ → Disjoint L V → Q.Mem (fun _ => fibre T φ β) → ∃ Z, Q.k Z ∧ s * exc ⊤ Z ≤ T.unit / σ.unit Y * (s + θ) * (rk (Y.frame (σ.div (v + w))) + ε) ∧
          (Y.gauss.mean fun y => dep θ (lat (Q.emb () Z)) ((r y).submodulePreimage (ball θ) ⊔ (sub (fibre T φ β y)).pow α)) ≤ T.unit * β.area * (s + θ) * ε := by
  obtain ⟨t, t₀, small, big, tiny⟩ : ∃ t > 0, 0 < 1 - 3 * t ^ 2 ∧ letI f := (1 + t ^ 2) ^ 2 * (rk (Y.frame (σ.div (v + w))) + t ^ 2) + t ^ 2 + 8 * t
      f < (1 - 3 * t ^ 2) * (rk (Y.frame (σ.div (v + w))) + ε) ∧ t * f < (1 - 3 * t ^ 2) * (ε - t ^ 2) := by
    refine (Eventually.and ?_ (.and ?_ ?_)).exists_gt <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [ε₀])
  refine ⟨t ^ 2 / 16, by positivity, (W.upper packs boxed v₀ (pow_pos t₀ 2)).mono fun δ upper θ one s s₀ T m width α _ U r H N h near d => ?_⟩
  have θ₀ : 0 < s + θ := by positivity
  have θ₁ : 1 ≤ s + θ := by linarith
  obtain ⟨B, S, mB, le, cS, dS, oB, near⟩ := Common.Near.exists_off near h.countable (Y.countable.union T.countable) (h.off.union_left (d.symm.mono_right le_sup_right))
    fun _ => h.on
  replace oB := oB ()
  have close : (Y.gauss.mean fun y => gap (s + θ) ((r y).submodulePreimage (ball (s + θ))) ((ball (s + θ) ⊔ sub (B () y)).comap .inl)) ≤ (s + θ) * (t ^ 2 / 16) := by
    grw [← near (), ← Weight.const_mul]
    refine Y.gauss.mean.mono_ae (h.integral.mono fun y i => ?_)
    grw [← sup_bot_eq (ball _ : K.Mod Unit), ← sub.map_bot, preact_eq_comap _ _ (act_ball_le i _), ball_prod, gap_comap _ le_sup_left le_sup_left, (gap_ball θ₀.le).1,
      (gap_ball θ₀.le).2, gap_le_dist θ₀.le]; simp
  have solved : Solved X S (s + θ) (t ^ 2 / 8) fun y => (ball (s + θ) ⊔ sub (B () y)).comap .inl := by
    obtain ⟨β, _, G, f, l⟩ := tells (B := B ()) mB _ θ₁ ((s + θ) * (t ^ 2 / 8)) (by positivity)
    refine ⟨fun y => ⟨by sites, (ball_le_comap ..).trans (comap_mono _ le_sup_left)⟩, _, inferInstance, Mat.inl.comp .inl, G, f, l.trans' (Y.gauss.mean.mono fun y => ?_)⟩
    grw [← Lin.Sub.comap_comap, gap_comap _ ((ball_le_comap ..).trans (comap_mono _ le_sup_left)) le_sup_left, (gap_ball θ₀.le).2]
  have c₁ := close.trans' (Y.gauss.mean.mono fun y => le_add_of_nonneg_right (dep_nonneg ..))
  have c₂ := close.trans' (Y.gauss.mean.mono fun y => le_add_of_nonneg_left (dep_nonneg ..))
  have pos := mul_pos θ₀ (pow_pos t₀ 2)
  obtain ⟨L, cL, dL, upper⟩ := upper _ θ₁ T m width (h.mono le cS (dS.mono_left le_sup_left)) solved (by sites) (by linarith) (by nlinarith only [θ₁, pow_pos t₀ 2])
  refine ⟨L ∪ S, cL.union cS, by sites, ?_⟩
  filter_upwards [upper, X.thin_fits m, Cell.thin_ne_zero] with β upper f z V φ b d mA
  have := Cell.area_pos.2 z; have := T.unit_pos; have := σ.unit_pos Y
  replace upper := upper b d
  have rA := b.exc_top_fibre f; have oA := (b.fam f).on
  have u₀ : 0 < T.unit / σ.unit Y := by positivity
  have μ₀ : 0 < T.unit * β.area := by positivity
  generalize T.unit / σ.unit Y = u, T.unit * β.area = μ at u₀ μ₀ upper rA ⊢
  set A := fibre T φ β
  obtain ⟨M, Z, kZ, l, rZ, x⟩ := exists_excess_le_dep Q (B := B ()) (k := u / (μ * t)) (ε := u * (s + θ) * t) upper mB mA (cS.union b.countable) (by sites) oB oA θ₀.le (by positivity) s₀
    (by positivity)
  have y := Y.gauss.mean.mono (f := fun y => dep θ (lat (Q.emb () Z)) ((r y).submodulePreimage (ball θ) ⊔ (sub (A y)).pow α)) fun y => show _ ≤
      dep (s + θ) M ((ball (s + θ) ⊔ sub (B () y)).comap .inl ⊔ (sub (A y)).pow α) +
        μ * dep (s + θ) ((ball (s + θ) ⊔ sub (B () y)).comap .inl) ((r y).submodulePreimage (ball (s + θ))) by
    grw [← dep_twist s _ _ _ (lat_le_ball _) s₀, l, dep_ball_sup θ₀.le, ← rA y, ← dep_sup_pow_le θ₀.le (oA y) M (Lies.lies_submodulePreimage (by simp) (show On _ _ by sites [h.on y]))]
    simp [← preact_twist]
  rw [Weight.map_add, Weight.const_mul] at y
  rw [cost, show u / (μ * t) * (μ * (7 * t ^ 2 * (s + θ))) = u * (s + θ) * (7 * t) by field_simp] at x
  have p₁ := dep_nonneg (s + θ) (ball 0) M
  have p₂ := Y.gauss.mean.nonneg fun y => dep_nonneg (s + θ) M ((ball (s + θ) ⊔ sub (B () y)).comap .inl ⊔ (sub (A y)).pow α)
  generalize dep (s + θ) (ball 0) M = a, (Y.gauss.mean fun y => dep (s + θ) M ((ball (s + θ) ⊔ sub (B () y)).comap .inl ⊔ (sub (A y)).pow α)) = j at x y rZ p₁ p₂
  refine ⟨Z, kZ, rZ.trans (le_of_mul_le_mul_left (by linear_combination x + u * (s + θ) * big.le + (1 - 3 * t ^ 2) * (u / (μ * t)) * p₂) small), ?_⟩
  have : j ≤ μ * (s + θ) * (ε - t ^ 2) := le_of_mul_le_mul_left (by
    have e : μ * t * (u / (μ * t)) = u := by field_simp
    linear_combination μ * t * (x + (1 - 3 * t ^ 2) * p₁) + μ * u * (s + θ) * tiny.le - (1 - 3 * t ^ 2) * j * e) (mul_pos u₀ small)
  linear_combination y + this + μ * (c₂ + 15 / 16 * pos.le)

end SteinbergForms.Canonical.PairedFactors
