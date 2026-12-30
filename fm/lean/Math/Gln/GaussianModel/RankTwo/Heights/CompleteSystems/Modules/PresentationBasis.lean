import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.Defs
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.Basis
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.LatticeMaps

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Congruence Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {γ : Weight P} {𝓢 : Surface K P} {T T' : Set Site} {X X' : Frame K P} {Y : K.Mod Unit}
  {V : ℕ → Space K P} {Ψ : ℕ → K.Sub (Unit ⊕ Unit)} {Λ : ℕ → ℝ} {m n : ℕ} {k v θ δ ε ε' Λ₀ : ℝ} {B : P → K.Sub Unit}

@[simps] def _root_.RankTwoForms.Heights.Space.move (g : Equiv.Perm Site) (N : Space K P) : Space K P := ⟨g '' N.sites, perm g N.source, fun z => perm g (N.kernel z), N.rank⟩

section
variable {N : Space K P} (g : Equiv.Perm Site)

omit [ValuedField K] in
theorem valid_move (n : N.Valid) : (N.move g).Valid :=
  ⟨n.countable.image g, On.image n.source_on g, fun z => On.image (n.kernel_on z) g, by simpa using n.rank_eq, n.rank_pos⟩

omit [ValuedField K] in
theorem samp_move_eq_of_valid (n : N.Valid) : (N.move g).toSample₂ = N.toSample₂ := by have := n.hasLim; simp [Space.toSample₂, Space.move]

theorem lat_move (N : Space K P) : (N.move g).lat = move g N.lat := by simp [Space.lat]

theorem vanish_move (N : Space K P) (e) : (N.move g).vanish e = fun z => move g (N.vanish e z) := by simp only [Space.vanish, move_vanish, lat_move]; rfl

end

def IsRel (γ : Weight P) (N : Space K P) (Ψ : K.Sub (Unit ⊕ Unit)) (θ Λ e : ℝ) : Prop := ∃ Q ∈ Icc (ball θ) (ball 0),
  letI R := (sub Ψ).relImage (ball θ) ⊔ ball θ
  LenLe e Q R ∧ LenLe e (ball 0 ⊓ R) Q ∧
    len (ball 0) Q + Λ * γ.lenShare (N.vanish fun _ => θ) Q ≤ γ.lenHull Λ (ball 0) (N.vanish fun _ => θ) + e * (1 + Λ * N.rank)

structure Based (γ : Weight P) (T : Set Site) (V : ℕ → Space K P) (Ψ : ℕ → K.Sub (Unit ⊕ Unit)) (Λ : ℕ → ℝ) (m : ℕ) (v θ ε : ℝ) (X : Frame K P)
    (Y : K.Mod Unit) (n : ℕ) (M : Space K P) : Prop extends M.Valid where
  source : M.source = ⊤
  rank : M.rank = n * X.rank
  disjoint : Disjoint T M.sites
  unit : v * X.κ * M.rank ∈ Icc 1 (1 + ε)
  presents : Nonempty (Presentation γ M.sites M.kernel X Y n θ ε)
  balanced : M.toSample₂.BalancedAt γ θ ε M.rank⁻¹
  rel : ∀ i < m, IsRel γ (V i * M) (Ψ i) θ (Λ i * X.κ) (ε * θ)

theorem Based.move {M} (g : Equiv.Perm Site) (h : Based γ T V Ψ Λ m v θ ε X Y n M) (κ : X'.κ = X.κ) (r : X'.rank = X.rank)
    (e : ∀ z, X'.kernel z = perm g (X.kernel z)) :
    Based γ (g '' T) (fun i => (V i).move g) (fun i => perm g (Ψ i)) Λ m v θ ε X' (move g Y) n (M.move g) := by
  obtain ⟨p⟩ := h.presents
  refine ⟨valid_move g h.1, by simp [h.source], r ▸ h.rank, (disjoint_image_iff g.injective).2 h.disjoint, κ ▸ h.unit,
    ⟨⟨(perm g).onMap p.map, by rw [← Hom.map_graph]; exact On.image p.on_map g, fun z => ?_, ?_, ValuedField.move g p.rel, ?_, ?_, ?_⟩⟩,
    samp_move_eq_of_valid g h.1 ▸ h.balanced, fun i l => ?_⟩
  · simpa [e] using (perm g).mono (p.image_le z)
  · simpa [move_act] using (ValuedField.move g).mono p.act_le
  · simpa using (ValuedField.move g).mono p.rel_le
  · exact r ▸ (γ.congr fun z => by rw [← len_move g p.rel]; simp [e]).trans_le p.share
  · exact le_trans (by rw [← len_move g (Y.pow _)]; simp [move_act]) p.onto
  obtain ⟨Q, q, a, b, c⟩ := h.rel i l
  refine ⟨ValuedField.move g Q, ⟨by simpa using (ValuedField.move g).mono q.1, by simpa using (ValuedField.move g).mono q.2⟩,
    by simpa using a.move g, by simpa using b.move g, ?_⟩
  rwa [show (V i).move g * M.move g = (V i * M).move g by ext : 1 <;> simp [image_union, funext_iff], vanish_move, ← move_ball g, len_move, γ.lenShare_move, γ.lenHull_move, κ]

theorem lower_presentation (p : Presentation γ T B X Y n θ ε) (t : T ⊆ T') (l : δ ≤ θ) (e : ε * θ ≤ ε' * δ) (r : 0 ≤ X.rank) :
    Nonempty (Presentation γ T' B X Y n δ ε') := by
  have w : Y.pow (Fin n) ≲ (twist θ Y).pow _ := by gcongr; within
  have u : p.rel ≲ᵤ fun z => (twist θ Y ⊔ sub (X.kernel z)).pow _ := ⟨θ, fun z => ((twist θ).mono p.rel_le).trans (by simp [sup_pow])⟩
  exact ⟨{ p with
    on_map := On.mono p.on_map t
    share := (γ.lenShare_mono (fun z => by gcongr) le_rfl u).trans (p.share.trans (by gcongr ?_ * _))
    onto := (len_mono_right _ (by gcongr) (by within)).trans (p.onto.trans e) }⟩

theorem exists_based (x : X.Valid) (y : Y ≤ X.lat) (o : Off T (X, Y)) (cT : T.Countable) (pad : ∀ i, (V i).Valid ∧ (V i).sites = T ∧ (V i).source = ⊤ ∧ 0 ≤ Λ i)
    (p : 0 < θ) (pv : 0 < v) (e : ε ∈ Ioc 0 1) (price : 2 * v ≤ Λ₀) (small : X.κ * X.rank * v ≤ ε) (large : 2 ≤ v * X.κ)
    (deep : X.share 𝓢.g (fun _ => k) Y ≤ ε * θ) (lo : (1 - ε) * θ * v ≤ X.hull 𝓢 (k + θ) v Y) (hi : X.hull 𝓢 (k + θ) Λ₀ Y ≤ (1 + ε) * θ * v)
    (h : letI R := X.rel 𝓢 (k + θ) Λ₀ Y
      FinModule.Alike T (ε ^ 2 * θ * v) ⟨Y, fun i : Option (Fin m) => i.elim R fun i => (V i • X).rel 𝓢 (k + θ) (Λ i) ((V i).lat * Y) ⊔ R, X.κ * X.rank⟩
        (.presented θ v fun i => i.elim ⊥ (Ψ ·))) :
    ∃ n M, Based 𝓢.g T V Ψ Λ m v θ (24 * ε) X Y n M ∧ X.sites ⊆ M.sites ∧ ∀ W : Space K P, W.Valid → Disjoint W.sites M.sites → ∀ Θ ≥ θ, ∀ L ≥ 0,
      (W.toSample₂ * M.toSample₂).hullAt 𝓢.g Θ (L * X.κ) ≤ (padHull 𝓢 W (k + Θ) L (X, Y) / Θ + 10 * ε * L) * (X.κ * M.rank * W.rank) := by
  have κ0 := x.κ_pos; have r0 := x.rank_pos; have e0 := e.1; have L0 : 0 < Λ₀ := by linarith
  have ⟨d, oY⟩ := o; dsimp only at d oY h
  have et := mul_pos e0 p
  have min := x.isLenMinimiser 𝓢 (k + θ) Λ₀ Y; have eq := x.hull_eq_rel 𝓢 (k + θ) Λ₀ Y; have gap := x.mul_share_rel_le 𝓢 (k + θ) Λ₀ v Y
  have oR := x.lies_rel 𝓢 (k + θ) Λ₀ oY
  generalize X.rel 𝓢 (k + θ) Λ₀ Y = R at *
  have r := min.le; have r' := min.within; clear min
  have σ0 := x.share_nonneg 𝓢.g (fun _ => k + θ) R
  have lenR : X.len Y R ≤ (1 + ε) * θ * v := by linarith [mul_nonneg L0.le σ0]
  have shR : X.share 𝓢.g (fun _ => k + θ) R ≤ 2 * ε * θ := le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right price σ0]) pv
  obtain ⟨n, w₁, w₂⟩ : ∃ n : ℕ, 1 ≤ n * (X.κ * X.rank * v) ∧ n * (X.κ * X.rank * v) ≤ 1 + ε := by
    have u : 0 < X.κ * X.rank * v := by positivity
    exact ⟨_, (div_le_iff₀ u).1 (Nat.le_ceil _), by linarith [(lt_div_iff₀ u).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (one_div_pos.2 u).le))]⟩
  have : NeZero n := ⟨by rintro rfl; norm_num at w₁⟩
  obtain ⟨s, off, into, near⟩ := exists_basis (ι := Fin n) h cT (Lies.compl oY d) (by simpa [inv_le_iff_one_le_mul₀ pv, mul_assoc] using w₁) pv p e
  have top : Y.pow (Fin n) ≤ X.lat.pow _ := by gcongr
  have rn : R.pow (Fin n) ≤ Y.pow _ := by gcongr
  have rn' : Y.pow (Fin n) ≲ R.pow _ := by gcongr
  dsimp only at into
  have onto : len (Y.pow _) (s.act (ball 0) ⊔ R.pow _) ≤ 6 * ε * θ := by
    have a : LenLe _ (ball 0 ⊓ s.submodulePreimage (R.pow _)) (ball θ) := (near none).1.trans_le (by simp [relImage])
    have w := act_within_iff.1 (by within : s.act (ball 0) ≲ R.pow _)
    have b := len_triangle (ball 0) _ _ (by within) a.within
    have c := len_eq_of_le_left into (R.pow _)
    rw [len_pow .., len_act_eq s (by within), x.len_eq] at c; rw [len_ball_ball p.le, len_inf] at b
    simp only [Nat.card_fin, Nat.card_unique, Nat.cast_one] at b c
    linarith [a.le, mul_le_mul_of_nonneg_left lenR (by positivity : 0 ≤ n * (X.κ * X.rank)), mul_le_mul_of_nonneg_left w₂ (by positivity : 0 ≤ (1 + ε) * θ),
      mul_le_mul_of_nonneg_left e.2 et.le]
  obtain ⟨M, vM, source, rank, dM, sub, os, ker⟩ := exists_space x.1 cT d off (into.trans top)
  rw [Nat.card_fin, min_eq_left (le_of_mul_le_mul_left (by linarith [e.2]) (mul_pos pv κ0))] at rank
  have ρ0 := vM.rank_pos
  have lM : M.lat = ball 0 := by simp [Space.lat, source]
  have lift {J : K.Mod Unit} {l c : ℝ} (h : X.share 𝓢.g (fun _ => l) J ≤ c) : n * 𝓢.g.lenShare (X.vanish fun _ => l) J ≤ c * M.rank := by
    rw [x.lenShare_eq, ← mul_assoc, ← rank, mul_comm]; gcongr
  have big : (1 - ε) * θ * (v * X.κ * M.rank) ≤ n * 𝓢.g.lenHull (v * X.κ) Y (X.vanish fun _ => k + θ) := by
    rw [rank]; linarith [mul_le_mul_of_nonneg_left ((le_div_iff₀ x.unit_pos).1 lo) n.cast_nonneg]
  have unit : v * X.κ * M.rank ∈ Icc 1 (1 + 24 * ε) := by rw [rank]; constructor <;> linarith
  have slack := mul_le_mul_of_nonneg_left unit.1 et.le
  have maps : Maps 𝓢.g M X.toSpace s k θ (10 * ε) := by
    have low : 𝓢.g.lenShare (pull X.toSpace s k) M.lat ≤ ε * θ * M.rank := by
      rw [lM, lenShare_pull _ (into.trans top)]
      exact (𝓢.g.lenShare_le_lenShare _ into).trans (by simpa [lenShare_pow _ y] using lift deep)
    refine ⟨vM, x.1, sub, os, lM ▸ into.trans top, ker, p, by linarith [mul_pos et ρ0], ?_⟩
    suffices (1 - 9 * ε) * θ * M.rank ≤ 𝓢.g.lenShare (pull X.toSpace s (k + θ)) M.lat by linarith
    have a := mul_lenHull_le_pow 𝓢.g (Fin n) (by within_all : Y ≲ᵤ X.vanish fun _ => k + θ) (mul_pos pv κ0).le
    simp only [pow_vanish, Nat.card_fin] at a
    replace a := a.trans ((𝓢.g.lenHull_le _ _ (sup_le into rn)).trans (add_le_add onto (mul_le_mul_of_nonneg_left (𝓢.g.lenShare_sup_le ..) (by positivity))))
    rw [lenShare_pow _ (r.trans y), Nat.card_fin] at a; rw [lM, lenShare_pull _ (into.trans top)]
    exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left (lift shR) (mul_pos pv κ0).le]) (mul_pos pv κ0)
  refine ⟨n, M, ⟨vM, source, rank, dM, unit, ⟨⟨s, os, ker, into, _, rn, ?_, (len_mono_right _ le_sup_left).trans (by linarith)⟩⟩, ?_, fun i l => ?_⟩, sub,
    fun W w dW Θ l L q => ?_⟩
  · have a := lenShare_le_of_le 𝓢.g (B := vanish Y X.kernel fun _ => θ) (C := X.vanish fun _ => k + θ)
      (fun z => sup_le le_sup_right (le_sup_of_le_left le_sup_right)) r (twist_le Y p.le) (by within_all) (by within_all)
    have b := 𝓢.g.lenShare_twist θ (X.vanish fun _ => k) Y
    have c : 𝓢.g.share X.kernel (span Y) ≤ X.rank := x.mean_share (v := 𝓢.g) ▸ by gcongr; simpa using span.mono y
    have g : (1 - ε) * θ ≤ X.share 𝓢.g (fun _ => k + θ) Y := le_of_mul_le_mul_left (by linarith [x.hull_le_share 𝓢 (k + θ) v Y]) pv
    simp only [twist_vanish] at b
    rw [b, 𝓢.g.lenShare_vanish_const _ _ p.le, x.lenShare_eq, x.lenShare_eq, x.lenShare_eq] at a
    rw [𝓢.g.congr fun z => len_pow R _, Weight.const_mul, Nat.card_fin, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (?_ : 𝓢.g.lenShare (vanish Y X.kernel fun _ => θ) R ≤ _) n.cast_nonneg
    linarith [mul_le_mul_of_nonneg_left c p.le, mul_le_mul_of_nonneg_left (add_le_add (add_le_add deep shR) g) r0.le, mul_pos et r0]
  · refine Samp.BalancedAt.of_le (μ := v * X.κ) ?_ ((inv_le_iff_one_le_mul₀ ρ0).2 unit.1)
    have := maps.le_hull y (r.trans y) r' (mul_pos pv κ0).le
    rw [Samp.BalancedAt, hullAt_space vM, le_div_iff₀ p]
    simp only [lM, Nat.card_fin, vM.rank_toSample, Weight.const, Weight.IsMean.mass_eq] at this ⊢
    linarith [mul_le_mul_of_nonneg_left (lift shR) (mul_pos pv κ0).le]
  · obtain ⟨w, rfl, top, q⟩ := pad i
    have one (J : K.Mod Unit) : (V i).lat * J = J := by simp [Space.lat, top]
    have z := x.smul w d; have both := maps.mul w dM; have := w.rank_pos
    have lM : (V i * M).lat = ball 0 := by rw [Space.lat_mul w vM dM, one, lM]
    have y : Y ≤ (V i • X).lat := by rwa [Frame.lat_smul w x d, one]
    have min : 𝓢.g.IsLenMinimiser (Λ i * X.κ) _ _ _ := z.isLenMinimiser 𝓢 (k + θ) (Λ i) Y
    obtain ⟨a, b⟩ := near (some ⟨i, l⟩)
    simp only [Option.elim, one] at a b
    generalize (V i • X).rel 𝓢 (k + θ) (Λ i) Y = J at *
    have j := min.le
    refine ⟨_ ⊔ ball θ, ⟨le_sup_right, sup_le inf_le_left (by gcongr)⟩, (a.sup (.of_le le_sup_right)).mono, b.mono, ?_⟩
    obtain ⟨u, ln⟩ := Maps.len_preact (J := J ⊔ R) into (by within [min.within])
    have sh := both.share_preact lM.ge ((sup_le j r).trans y)
    have low := both.le_hull y (r.trans y) r' (mul_nonneg q κ0.le)
    have rel : n * 𝓢.g.lenShare ((V i • X).vanish fun _ => k + θ) R ≤ 2 * ε * θ * (V i * M).rank := by
      rw [z.lenShare_eq, ← one R, toSpace_smul, Space.share_mul_left w x.1 d _ _ (Lies.compl oR d)]; simp only [Space.mul_rank, rank]
      linarith [mul_le_mul_of_nonneg_left shR (by positivity : 0 ≤ n * ((V i).rank * X.rank))]
    have sum := mul_le_mul_of_nonneg_left (𝓢.g.lenShare_sup_le ((V i • X).vanish fun _ => k + θ) J R) n.cast_nonneg
    rw [← toSpace_smul, Nat.card_fin] at sh low; rw [← min.eq, lM] at low; rw [Nat.card_fin, ← len_inf] at ln
    rw [𝓢.g.lenShare_sup_of_le fun z => le_sup_of_le_left (by simp [lM])]
    have L := mul_nonneg q κ0.le
    linarith [len_mono_right (ball 0) (le_sup_left (a := ball 0 ⊓ s.submodulePreimage ((J ⊔ R).pow _)) (b := ball θ)), mul_le_mul_of_nonneg_left rel L,
      mul_le_mul_of_nonneg_left (add_le_add sh sum) L, mul_le_mul_of_nonneg_left (len_mono_right Y (le_sup_left (b := R)) min.within) n.cast_nonneg]
  · have := w.lies; have := w.rank_pos; have := p.trans_le l
    have : Lies M.sites (s.act (ball 0)) := by rw [act_eq_relImage]; sites
    have := ((maps.mono l).mul w dW).hull_le (Z := W.lat * Y) le_rfl (by rw [maps.act_lat w dW, ← smul_pow_eq, lM]; gcongr)
      (Space.mul_le_lat w x.1 (dW.mono_right sub) le_rfl y w.lies oY) (mul_nonneg q κ0.le)
    rw [← Space.toSample_mul w vM dW, hullAt_space (w.mul vM dW), div_le_iff₀ ‹0 < Θ›]
    refine this.trans_eq ?_
    simp only [padHull, Frame.hull, toSpace_smul, κ_smul, Space.mul_rank, rank, Nat.card_fin]; field_simp

end RankTwoForms.Heights.Complete
