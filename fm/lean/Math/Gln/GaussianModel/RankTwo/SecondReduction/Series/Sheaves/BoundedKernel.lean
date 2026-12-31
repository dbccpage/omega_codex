import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.BoundedSequences
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.LimitsOfConstants
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.TransversalPreimages
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.SeriesOfFunction
import Gln.GaussianModel.RankTwo.Square.Kernels.Main

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations hiding red
open GaussianFoundations.Galois Maass Lin.Sub Filter Topology Real ValuedField Square

variable {τ : Scale} {L : Lin} [World L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {ψ α : Posn → ℝ} {ε δ w w' M x y : ℝ}

theorem slopesGe_inf_neutral {X N : L.Sub Unit} (s : SlopesGe 0 ⊥ X x) (b : Bdl X) (n : Neutral N) (i : Indep X N) : SlopesGe 0 ⊥ (X ⊓ N) x := by
  have q : IsSubbundlePair ⊥ X := ⟨Bdl.bot, b, bot_le⟩
  exact (step_eq_right ⟨Bdl.bot, Bdl.inf b n.1, bot_le⟩).1 (by simpa [(step_eq_right q).2 s] using step_inf_pow q n x)

theorem slopesGe_right {X : L.Sub ι} (s : SlopesGe 0 ⊥ X x) (b : Bdl X) : SlopesGe 0 ⊥ (X.right κ) x := by
  have q : IsSubbundlePair ⊥ X := ⟨Bdl.bot, b, bot_le⟩
  exact (step_eq_right ⟨Bdl.bot, Bdl.right b, bot_le⟩).1 (by simpa [(step_eq_right q).2 s] using step_right (κ := κ) q x)

theorem slopesGe_pow {X : L.Sub Unit} (s : SlopesGe 0 ⊥ X x) (b : Bdl X) : SlopesGe 0 ⊥ (X.pow κ) x := by
  have q : IsSubbundlePair ⊥ X := ⟨Bdl.bot, b, bot_le⟩
  exact (step_eq_right ⟨Bdl.bot, Bdl.pow b, bot_le⟩).1 (by simpa [(step_eq_right q).2 s] using step_pow (κ := κ) q x)

variable [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {F G : Q.Factor}

theorem ht_series_le (d : Disjoint F.sites G.sites) (t : Q.Tame α) (g : Q.Margin ψ x y) (m : mass α ≤ w) (l : w ≤ F.width) (m' : comass α ≤ w')
    (k : x ≤ w') (l' : w' ≤ G.width) :
    F.width * G.width * ht ((F.D G α ⊓ F.T w ⊓ G.T w' ⊔ G.K ψ) ⊓ (F.T w ⊓ G.T w')) ≤ y * (mass α * w' + comass α * w + Q.E α) := by
  have n : Neutral (F.D G α ⊓ F.T w ⊓ G.T w') := Neutral.inf (Neutral.inf (by simp) (by simp)) (by simp)
  have r := Factor.le_rk_D_T d t m l m' l'
  have le : F.D G α ⊓ F.T w ⊓ G.T w' ≤ F.T w ⊓ G.T w' := by order
  generalize F.D G α ⊓ F.T w ⊓ G.T w' = D at *
  have b := Bdl.inf (G.bundle_kernel_inf_truncation g.tame w') (F.bundle_T w)
  have s := (slopesGe_inf_neutral (g.slopes G k l') (G.bundle_kernel_inf_truncation g.tame w') (F.neutral_T w) (by sites [F.on_T w, G.on_T w', G.on_K ψ])).of_sup
    ⟨Bdl.bot, b, bot_le⟩ n.1 bot_le (X := (D ⊔ G.K ψ) ⊓ (F.T w ⊓ G.T w')) (by rw [sup_inf_assoc_of_le _ le]; ac_rfl)
  have h := slopesGe_zero.1 s D n.1 le_rfl (le_inf le_sup_left le)
  have p := t.profile.mass_nonneg; have p' := t.profile.comass_nonneg; have y0 := g.tame.profile.comass_nonneg.trans g.comass_le
  have e : F.width * G.width * rk (F.T w ⊓ G.T w') = w * w' := by
    rw [Indep.rk_inf (by sites [F.on_T w, G.on_T w']), mul_mul_mul_comm, F.rk_T (p.trans m) l, G.rk_T (p'.trans m') l']
  have := F.width_pos; have := G.width_pos
  calc _ ≤ F.width * G.width * (y * (rk (F.T w ⊓ G.T w') - rk D)) := by
        gcongr; nlinarith [n.2, rk_mono (inf_le_right : (D ⊔ G.K ψ) ⊓ (F.T w ⊓ G.T w') ≤ _)]
    _ ≤ _ := by rw [mul_left_comm]; gcongr; nlinarith [mul_nonneg p p']

variable (Q) in
structure Probes where
  F : ℕ → Q.Factor
  k : ℕ → ℕ
  ξ : ℕ → Posn
  (w ℓ ρ : ℝ)
  w_pos : 0 < w
  ℓ_pos : 0 < ℓ
  ℓ_le : ℓ ≤ 1
  w_le (n) : w ≤ (F n).width
  le_mul (n) : (F n).width ≤ w * k n
  ξ_le (n) : (ξ n).1 ≤ ρ
  thin : Tendsto (fun n => (F n).width / k n) atTop (𝓝 0)

namespace Probes
variable (P : Probes Q) (n : ℕ)

def m : ℝ := (P.F n).width / P.k n
def φ : Posn → ℝ := strip (P.ξ n) P.ℓ (P.m n / P.ℓ)
def J (t : Posn) : L.Sub Unit := (P.F n).K (shift t (P.φ n)) ⊓ (P.F n).T P.w

theorem k_pos : (0 : ℝ) < P.k n := pos_of_mul_pos_right ((P.F n).width_pos.trans_le (P.le_mul n)) P.w_pos.le
theorem m_pos : 0 < P.m n := div_pos (P.F n).width_pos (P.k_pos n)
theorem m_le : P.m n ≤ P.w := (div_le_iff₀ (P.k_pos n)).2 (P.le_mul n)
theorem k_mul : P.k n * P.m n = (P.F n).width := mul_div_cancel₀ _ (P.k_pos n).ne'
theorem tame : Q.Tame (P.φ n) := Q.tame_strip (div_pos (P.m_pos n) P.ℓ_pos).le
theorem profile : Profile (P.φ n) := (P.tame n).profile
@[simp] theorem mass_φ : mass (P.φ n) = P.m n := (mass_strip P.ℓ_pos.le).trans (mul_div_cancel₀ _ P.ℓ_pos.ne')
theorem isFn : Q.IsFn ⊤ (P.J n) := by have := P.profile n; unfold J; is_fn
theorem on_J (t) : On (P.F n).sites (P.J n t) := Class.inf _ (by simp) (by simp)
theorem tr_J (t) : Θ.tr t (P.J n 0) = P.J n t := by simp [J, PHom.map_inf, Factor.tr_K _ (P.profile n)]
theorem J_mem (t) : Θ.field (P.J n t) := Θ.field.inf (by simp) (by simp)
theorem continuous_J : Continuous (P.J n) := ((P.F n).continuous_K_shift (P.profile n)).inf continuous_const

theorem mul_excess_T_J_eq_one (t) : P.k n * exc ((P.F n).T P.w) (P.J n t) = 1 := by
  have a := (P.F n).rk_K_T ((P.profile n).shift t) (by simpa using P.m_le n) (P.w_le n)
  have b := (P.F n).rk_T P.w_pos.le (P.w_le n)
  rw [mass_shift, mass_φ] at a; rw [← P.k_mul] at a b
  rw [exc, J, sup_eq_left.2 inf_le_right]; apply mul_left_cancel₀ (P.m_pos n).ne'; linarith

theorem exists_bound : ∃ C > 0, ∀ n, comass (P.φ n) ≤ C * P.m n ∧ Q.E (P.φ n) ≤ C * P.m n ^ 2 := by
  obtain ⟨C, p, h⟩ := Kernels.strips (Q := Q)
  have l := P.ℓ_pos
  refine ⟨max (exp (P.ρ + sideOf P.ℓ)) (C * exp P.ρ / P.ℓ ^ 2), by positivity, fun n => ?_⟩
  have := P.m_pos n
  constructor
  · grw [φ, comass_strip_le l.le (by positivity), ← le_max_left, P.ξ_le n, mul_div_cancel₀ _ l.ne']
  · grw [φ, (h _ _ _ l.le P.ℓ_le (by positivity)).2, ← le_max_right, P.ξ_le n]; exact le_of_eq (by ring)

theorem exists_modulus (e : 0 < ε) : ∃ d > 0, ∀ n t t', ‖t - t'‖ ≤ d → P.k n * exc (P.J n t) (P.J n t') ≤ ε := by
  have l := P.ℓ_pos; have := sideOf_pos l
  obtain ⟨d, ⟨d0, short⟩, small⟩ := (Eventually.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 4⁻¹ by simp))
    (Taylor.eventually_small (f := fun d => volOf (sideOf P.ℓ + 2 * d)) (c := P.ℓ + ε * P.ℓ) (by simpa [volOf_sideOf l.le] using mul_pos e l))).exists
  refine ⟨d, d0, fun n t t' near => ?_⟩
  have := P.m_pos n; have := P.k_pos n
  have p : 0 ≤ P.m n / P.ℓ := by positivity
  have q := (P.profile n).shift
  have a := (P.F n).width_mul_exc_kernel_le (q t) (q t')
  have big {s} (h : ‖s - t'‖ ≤ d) : shift s (P.φ n) ≤ strip (P.ξ n + t' - (d, 0)) (volOf (sideOf P.ℓ + 2 * d)) (P.m n / P.ℓ) := by
    have ⟨a, b⟩ := norm_prod_le_iff.1 h
    rw [φ, shift_strip]
    refine strip_le_strip p le_rfl (boxAt_subset ?_ ?_ ?_ ?_) <;> simp [sideOf_volOf (a := sideOf P.ℓ + 2 * d) (by positivity), dist_eq_norm] at a b ⊢ <;> grind
  grw [mass_mono ((q t).sup (q t')) (profile_strip p) (sup_le (big near) (big (by simp [d0.le]))), mass_strip (volOf_nonneg (by positivity)), small, mass_shift,
    mass_φ, ← P.k_mul] at a
  grw [J, J, excess_inf_right_le]; field_simp at a ⊢; linarith

abbrev translate (s : Posn) : Probes Q := { P with ξ := (P.ξ · + s), ρ := P.ρ + s.1, ξ_le n := by simpa using P.ξ_le n }

theorem translate_J (s t) : (P.translate s).J n t = P.J n (t + s) := by simp [J, φ, m, add_assoc, add_comm s]

end Probes

namespace HugePrime
variable [Q.Crossings] {W : AllFields τ L} {Φ : HugePrime Q W}

theorem far_preimage {A : Posn → L.Sub κ} (a : Q.IsFn ⊤ A) (b : L.Map μ κ) (u) :
    Φ.far (fun t => b.preimage (A t)) u = (Φ.baseSubspaceEmb.onMap b).preimage (Φ.far A u) := by
  simp only [Lin.Map.preimage, relPreimage]
  rw [Φ.far_map (P := ⊤) (by is_fn), Φ.far_inf (P := ⊤) (P' := ⊤) (by is_fn) (by is_fn), Φ.far_comap a, far_const, ← Hom.map_graph]; rfl

variable (Φ) in
def Transversal (δ : ℝ) (H : L.Sub κ) (A : Posn → L.Sub Unit) : Prop :=
  ∀ u, ∀ θ > 0, exc (Φ.old H) ((Φ.far A u).pow κ) ≤ excMod θ (Φ.old H) ((Φ.far A u).pow κ) + δ

theorem IsTaylor.preimage {A : Posn → L.Sub Unit} {D} {b : L.Map μ κ} (z : Φ.IsTaylor G ψ ε (fun u => lat (Φ.far A u)) D) (a : Q.IsFn ⊤ A)
    (oA : ∀ t, On G.sitesᶜ (A t)) (o : On G.sitesᶜ b.graph) (p : Profile ψ) (c : Continuous ψ) (top : ∀ u, ψ u ≤ M) (m : mass ψ ≤ w) (l : w ≤ G.width)
    (e : Nat.card κ * ε < δ) (h : Φ.Transversal δ b.range A) :
    Φ.IsTaylor G ψ ((extent ψ + 1) * (extent ψ + 1 + M) * δ) (fun u => lat (Φ.far (fun t => b.preimage ((A t).pow κ)) u))
      ((b.graph ⊓ (G.T w).pow _ ⊓ (D.pow κ ⊔ (G.K ψ).pow κ).comap .snd).map .fst) := by
  have r : Φ.Family G.sitesᶜ fun _ => lat (Φ.old b.graph) := (Analytic.old o).family
  have t : Φ.Family G.sitesᶜ fun u => (lat (Φ.far A u)).pow κ := by
    simpa [Φ.far_pow a] using Family.far (Φ := Φ) (P := ⊤) (A := fun t => (A t).pow κ) (by is_fn) fun t => Class.pow _ (oA t)
  have r' := r.inf_comap t (Φ.continuous_depth c) .snd
  have d : 0 ≤ δ := (mul_nonneg (by positivity) z.nonneg).trans e.le
  have M0 := (p.nonneg 0).trans (top 0); have := extent_nonneg ψ; have := Φ.unit_pos
  have k (u) : Φ.far (fun t => b.preimage ((A t).pow κ)) u = (Φ.baseSubspaceEmb.onMap b).preimage ((Φ.far A u).pow κ) := by
    rw [far_preimage (by is_fn), Φ.far_pow a]
  have i := Φ.act_baseSubspaceEmb_ball b
  have v (Z : Φ.K.Mod κ) : (lat (Φ.old b.graph) ⊓ Z.comap .snd).map .fst = ball 0 ⊓ (Φ.baseSubspaceEmb.onMap b).submodulePreimage (Z ⊓ ball 0) := by
    rw [← baseSubspaceEmb_apply, Hom.map_graph, lat, ← ball_prod]; ext; simp [mem_map_fst, -Lin.Sub.mem_map, -ball_prod, mem_preact]; tauto
  refine ((((isTaylor_baseSubspace_inf_T o p m l).inf_comap (η := (extent ψ + 1) * δ) (z.right_pow (κ := κ) fun _ => lat_le_ball _) r t p c .snd
    (by rw [zero_add]; gcongr)).map r' p c .fst).near (δ := δ * M) (r'.map _) (.far (P := ⊤) (by unfold Lin.Map.preimage; is_fn)
      fun t => Class.HasMap.preimage o (Class.pow _ (oA t))) p (by positivity) (fun u n => ?_) fun u _ => ?_).mono (le_of_eq (by ring))
  · have q : 0 < Φ.depth ψ u := mul_pos (Φ.scale_pos u) ((p.nonneg u).lt_of_ne' n)
    have e : Φ.old b.range = (Φ.baseSubspaceEmb.onMap b).range := by simp [← baseSubspaceEmb_apply]
    rw [v, k]
    refine (len_mono_left (Y := ball 0 ⊓ (Φ.baseSubspaceEmb.onMap b).submodulePreimage (sub ((Φ.far A u).pow κ) ⊔ ball (Φ.depth ψ u)))
      (by grw [← lat_pow, lat_le_sub]; gcongr; simp) _ inf_le_left.within_sup).trans ?_
    grw [len_preact_preimage (e ▸ i) _ q, ← e, h u _ q, add_sub_cancel_left, depth, top u]; exact le_of_eq (by ring)
  · refine (len_of_le (le_sup_of_le_left ?_)).trans_le (by positivity)
    rw [v, k]
    refine le_inf (lat_le_ball _) (act_le_iff.1 (le_trans (b := lat ((Φ.far A u).pow κ)) ?_ (le_inf (by simp) (lat_le_ball _))))
    exact le_lat_iff.2 ⟨by simp [Lin.Map.image_preimage], by grw [lat_le_ball, i, lat_le_ball]⟩

variable [Q.Interpolation] [HasCopies L] {κ : ℕ → Type} [∀ n, Finite (κ n)] {b : ∀ n, L.Map μ (κ n)} {S : Set Site} {N H : ℝ}

theorem BoundedSeq.preimage (P : Probes Q) (o : ∀ n, (P.F n).sites ⊆ S ∧ On S (b n).graph) (N0 : 0 < N) (card : ∀ n, Nat.card (κ n) ≤ N * P.k n)
    (h : ∀ n, Bdl (b n).graph ∧ ht (b n).graph ≤ H ∧ (b n).range ≤ ((P.F n).T P.w).pow _)
    (tr : ∀ δ > 0, ∀ᶠ n in atTop, Φ.Transversal δ (b n).range (P.J n)) :
    Φ.BoundedSeq S fun n u => lat (Φ.far (fun t => (b n).preimage ((P.J n t).pow _)) u) := by
  have f (n) : Q.IsFn ⊤ fun t => (b n).preimage ((P.J n t).pow _) := by have := P.isFn n; unfold Lin.Map.preimage; is_fn
  have ℓ0 := P.ℓ_pos; have w0 := P.w_pos
  refine .of_series (fun n => .far (f n) fun t => Class.HasMap.preimage (o n).2 (Class.pow _ (On.mono (P.on_J n t) (o n).1)))
    (fun θ p ε e => ?_) fun ρ M ψ g => ?_
  · have q : 0 < θ + 1 := by positivity
    obtain ⟨d, d0, mod⟩ := P.exists_modulus (ε := ε / (θ + 1) / N) (by positivity)
    refine ⟨d, d0, .of_forall fun n u u' _ _ l => ?_⟩
    refine (len_mono_right _ (sup_le_sup_left (ball_le_ball (lt_add_one θ).le) _) (lat_le_ball _).within_sup).trans ?_
    have k (t) : exc ((b n).preimage ((P.J n (u + t)).pow _)) ((b n).preimage ((P.J n (u' + t)).pow _)) ≤ ε / (θ + 1) := by
      have := exc_nonneg (P.J n (u + t)) (P.J n (u' + t))
      grw [Lin.Map.excess_preimage_le₄, excess_pow, card n, mul_assoc, mod n (u + t) (u' + t) (by simpa)]; field_simp; rfl
    have := Φ.hasLim (f n)
    rw [len_lat_sup_ball (lat_le_ball _) _ q.le, ← mul_excMod _ _ q, ← le_div_iff₀' q]
    exact (reducedExcess_le_excess _ _ q).trans (Φ.limit.excess_lim_le₂ (.of_forall fun _ => k _))
  obtain ⟨C, C0, c⟩ := P.exists_bound
  obtain ⟨y, k⟩ : ∃ y, Q.Margin ψ y y := ⟨_, (Q.exists_margin ρ).choose_spec.2 g⟩
  obtain ⟨M, top⟩ : ∃ M, ∀ u, ψ u ≤ M := ⟨_, g.le⟩
  have M0 := (g.nonneg 0).trans (top 0); have := extent_nonneg ψ; have m0 := g.profile.mass_nonneg; have y0 := m0.trans k.mass_le
  filter_upwards [eventually_ge_atTop y, eventually_ge_atTop (C * P.w + mass ψ)] with w wy big
  have w0 := y0.trans wy
  refine ⟨w * H + N * (y * (w + 2 * C * P.w)), fun ε e => ?_⟩
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, (extent ψ + 1) * (extent ψ + 1 + M) * δ = ε := ⟨_, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  filter_upwards [tr δ d, (P.thin.const_mul (N * (2 * C))).eventually (gt_mem_nhds (a := δ) (by simpa))] with n tr (thin : _ * P.m n < _)
  filter_upwards [eventually_wide S w, eventually_off S] with G l s
  have dis : Disjoint (P.F n).sites G.sites := Set.subset_compl_iff_disjoint_right.1 ((o n).1.trans s)
  have m : mass (P.φ n) ≤ P.w := by simpa using P.m_le n
  have m' : comass (P.φ n) + mass ψ ≤ w := by grw [(c n).1, P.m_le n, big]
  have := P.m_pos n; have := P.k_pos n; have := G.width_pos
  have z := isTaylor_D_T (Φ := Φ) (ε := 2 * C * P.m n / P.k n) dis (P.tame n) g.profile g.continuous m (P.w_le n) m' l
    (by rw [← P.k_mul]; grw [(c n).2]; field_simp; norm_num)
  have e (u) : Φ.far (P.J n) u = Φ.probe (P.F n) (P.φ n) u ⊓ Φ.old ((P.F n).T P.w) :=
    Φ.far_inf (P := ⊤) (P' := ⊤) (by have := P.profile n; is_fn) (by is_fn) u
  simp only [← e] at z
  obtain ⟨bd, hb, r⟩ := h n
  have v := ht_series_le dis (P.tame n) k m (P.w_le n) (by linarith) wy l
  have b' : Bdl (((P.F n).D G (P.φ n) ⊓ (P.F n).T P.w ⊓ G.T w ⊔ G.K ψ) ⊓ ((P.F n).T P.w ⊓ G.T w)) := by
    apply_rules [Class.inf, Class.sup, Factor.bundle_T, Factor.isBundle_of_profile, G.bundle_K g.tame]
  generalize (P.F n).D G (P.φ n) ⊓ (P.F n).T P.w ⊓ G.T w = D at *
  have z := z.preimage (P.isFn n) (fun t => On.mono (P.on_J n t) ((o n).1.trans s)) (On.mono (o n).2 s) g.profile g.continuous top
    (k.mass_le.trans wy) l (by grw [card n]; exact thin.trans_eq' (by field_simp)) tr
  have q : (b n).graph ⊓ (G.T w).pow _ ≤ (((P.F n).T P.w ⊓ G.T w).pow _).comap .snd := by
    rw [pow_inf, Lin.Sub.comap_inf]; exact inf_le_inf (map_le_iff.1 (relImage_top (b n).graph ▸ r)) (pow_le_comap _ _)
  rw [← pow_sup, ← inf_eq_left.2 q, inf_assoc (_ ⊓ _), ← Lin.Sub.comap_inf, ← pow_inf, inf_comm _ (D ⊔ _)] at z
  generalize (D ⊔ G.K ψ) ⊓ ((P.F n).T P.w ⊓ G.T w) = B at *
  have b₁ := Bdl.inf bd (Bdl.pow (G.bundle_T w)); have b₂ := Bdl.comap (f := (.snd : Mat (μ ⊕ κ n) _)) (Bdl.pow b')
  refine ⟨_, z, Bdl.map (Bdl.inf b₁ b₂), map_le_iff.2 (inf_le_of_left_le (inf_le_of_right_le (pow_le_comap _ _))), ?_⟩
  have := ht_nonneg b'
  grw [ht_map_le _ (Bdl.inf b₁ b₂), ht_inf_le b₁ b₂, ht_comap_le _ (Bdl.pow b'), ht_pow b', mul_add, G.ht_inf_T_pow (On.mono (o n).2 s) bd w0 l, hb, card n,
    mul_assoc N, mul_left_comm]
  gcongr _ + _ * ?_
  grw [P.mass_φ, (c n).1, (c n).2, sq, ← P.k_mul] at v
  nth_grw 5 [P.m_le n] at v
  exact le_of_mul_le_mul_left (by linarith) (P.m_pos n)

end HugePrime
end RankTwoForms.Integers
