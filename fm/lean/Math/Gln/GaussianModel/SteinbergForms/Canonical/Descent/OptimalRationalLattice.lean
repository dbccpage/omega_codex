import Gln.GaussianModel.SteinbergForms.Canonical.Descent.BalancedLattice
import Gln.GaussianModel.SteinbergForms.Canonical.BestApproximation

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter
open Cover.Rational (Spanned)

variable {κ a : Type} [Finite κ] [Finite a] {U R : Set Site} {θ ε e c : ℝ}

section
variable {K F : Lin} [Tensor K] [ValuedField K] [Tensor F] [ValuedField F] {P : Type} (w : Weight P)

def score (c : ℝ) (lo : K.Mod κ) (J : P → K.Mod κ) (X : K.Mod κ) : ℝ := len X lo - c * w fun y => len X (J y)

theorem exists_score_maximiser (T : TorsionPair K κ) {Q : T.Sub → Prop} (q : GaussianFoundations.Flag.IsLat Q) (cl : IsClosed {X | Q X}) {J : P → K.Mod κ} (l : ∀ y, T.bot ≤ J y)
    (h : ∀ y, Q (T.elt (J y ⊓ T.top) ⟨le_inf (l y) T.le, inf_le_right⟩)) (p : 0 ≤ c) :
    ∃ N, Q N ∧ ∀ X : T.Sub, score w c T.bot J X.val ≤ score w c T.bot J N.val := by
  refine (exists_rational_max q cl (w.scale c p) h q.bot (1 - c * w.mass) le_rfl).imp fun N k => ⟨k.1, fun X => ?_⟩
  have e (X : T.Sub) y : len X.val (J y) = rk X - rk (X ⊓ T.elt (J y ⊓ T.top) ⟨le_inf (l y) T.le, inf_le_right⟩) := by
    rw [← excess_eq_rank_sub_rank_inf₂, TorsionPair.exc_eq_len_val]; exact (len_inf_of_le X.mem.2).symm
  have k := k.2 X
  simp only [score, e, ← TorsionPair.rk_eq, w.map_sub (.const _) (bdd_rank _)]
  simp at k ⊢; linarith

theorem score_mod_of_isScalingEmbedding {σ : SitedFieldEmbedding F K} (s : IsScalingEmbedding σ 1) {lo X : F.Mod κ} {J} (l : ∀ y, lo ≤ J y) (v : X ≲ lo) :
    score w c (s.mod lo) (s.mod <| J ·) (s.mod X) = score w c lo J X := by simp [score, s.len_mod _ _ v, fun y => s.len_mod _ _ (v.trans_le (l y))]

theorem score_mod_le {σ : SitedFieldEmbedding F K} (s : IsScalingEmbedding σ 1) {T : TorsionPair F κ} {J} (l : ∀ y, T.bot ≤ J y) (p : 0 ≤ c) (h : ∀ X : T.Sub, score w c T.bot J X.val ≤ e)
    {X} (m : X ∈ Set.Icc (s.mod T.bot) (s.mod T.top)) : score w c (s.mod T.bot) (s.mod <| J ·) X ≤ e := by
  let T' : TorsionPair K κ := ⟨s.mod T.top, s.mod T.bot, s.mod.mono T.le, by simpa using T.torsion⟩
  let f (X : T.Sub) : T'.Sub := T'.elt (s.mod X.val) ⟨s.mod.mono X.mem.1, s.mod.mono X.mem.2⟩
  have v X : (f X).val = s.mod X.val := rfl
  have i : Isometry f := .of_dist_eq fun X Y => by simp [v, TorsionPair.dist_eq, s.len_mod _ _ (TorsionPair.val_within ..)]
  obtain ⟨_, ⟨N, rfl⟩, k⟩ := exists_score_maximiser w T' (Q := (· ∈ Set.range f)) ⟨⟨⊥, rfl⟩, ⟨⊤, rfl⟩, by rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩; exact ⟨X ⊓ Y, by ext1; simp [v]⟩,
    by rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩; exact ⟨X ⊔ Y, by ext1; simp [v]⟩⟩ i.isClosedEmbedding.isClosed_range (fun y => s.mod.mono (l y))
    (fun y => ⟨T.elt (J y ⊓ T.top) ⟨le_inf (l y) T.le, inf_le_right⟩, Subtype.ext (s.mod.map_inf ..)⟩) p
  exact (k (T'.elt X m)).trans ((score_mod_of_isScalingEmbedding w s l (T.val_within N ⊥)).trans_le (h N))

structure Optimal (c ε : ℝ) (lo hi : K.Mod κ) (J : P → K.Mod κ) (N : K.Mod κ) : Prop where
  within : hi ≲ lo
  le (y) : lo ≤ J y
  mem : N ∈ Set.Icc lo hi
  max : ∀ X ∈ Set.Icc lo hi, score w c lo J X ≤ score w c lo J N + ε

namespace Optimal
variable {w} {lo hi N X : K.Mod κ} {J : P → K.Mod κ} (h : Optimal w c ε lo hi J N)
include h

theorem bdd (l : X ≤ hi) {J' : P → _} (k : ∀ y, J y ≤ J' y := by simp) : Bdd fun y => len X (J' y) :=
  .of_mem fun y => ⟨len_nonneg .., len_mono l ((h.le y).trans (k y)) h.within⟩

theorem above (l : X ≤ hi) : len X N ≤ c * (w fun y => len X (N ⊔ J y)) + ε := by
  have v := (sup_le l h.mem.2).trans_within h.within
  have k := h.max (X ⊔ N) ⟨le_sup_of_le_right h.mem.1, sup_le l h.mem.2⟩
  simp only [score, len_sup_eq X N _ v, fun y => len_sup_eq X N _ (v.trans_le (h.le y)), sup_eq_left.2 h.mem.1] at k
  have := h.bdd (J' := (N ⊔ J ·)) l; have := h.bdd (J' := J) h.mem.2
  simp at k; linarith

theorem below (l : X ≤ hi) : c * (w fun y => len N (J y)) ≤ len hi (X ⊔ lo) + c * (w fun y => len X (J y)) + ε := by
  have k := h.max (X ⊔ lo) ⟨le_sup_right, sup_le l (h.mem.1.trans h.mem.2)⟩
  simp only [score, len_sup, len_sup_of_le (h.le _)] at k
  linarith [len_mono_left h.mem.2 lo h.within, len_eq_of_le_left l lo h.within]

end Optimal
end

variable {n : ℕ} {ι : Type} {C : ι → Chart n} {Q : Common C}

abbrev Common.mod (Q : Common C) (p) := (Q.scales p).mod

theorem Common.exists_optimal {B : Family C a} (m : Q.Mem B) (f : Mat κ a) {Z : Q.F.Mod a} {lo hi : Q.F.Mod κ} (t : ℝ) (z : Z ∈ Set.Icc (ball t) (ball (-t)))
    (l : lo ≤ hi) (v : hi ≲ lo) (b : hi ≤ ball (-t)) (k : lo ≤ Z.comap f) (pc : 0 < c) (pε : 0 < ε) (u : U.Countable) (r : R.Countable) (d : Disjoint R U)
    (oB : ∀ p y, On U (B p y)) (rat : Spanned Q.k Z ∧ Spanned Q.k lo ∧ Spanned Q.k hi)
    (oZ : Lies U Z := by sites) (ol : Lies U lo := by sites) (oh : Lies U hi := by sites) : ∃ N ∈ Set.Icc lo hi, Spanned Q.k N ∧ Lies Rᶜ N ∧
      ∀ p, Optimal (C p).mean c ε (Q.mod p lo) (Q.mod p hi) (fun y => (Q.mod p Z ⊔ sub (B p y)).comap f) (Q.mod p N) := by
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt pε (3 * c)
  obtain ⟨M, w, A, ⟨_, mA, -⟩, -, s⟩ := Q.sample m t δ pδ
  have le j : lo ≤ (Z ⊔ sub (A j)).comap f := k.trans (comap_mono _ le_sup_left)
  obtain ⟨N, mN, rN, best⟩ := Q.ground.exists_best w rat.2.1 rat.2.2 l v le (fun j => by
    convert ((rat.2.2.prod rat.1).inf_sub Q.ground (Class.comap (f := f.comp .fst - .snd) _ (mA j))).map .fst
    ext x; refine ⟨fun ⟨a, b⟩ => ?_, ?_⟩
    · obtain ⟨z, i, _, m, e⟩ := Lin.Sub.mem_sup.1 b
      exact ⟨Sum.elim x z, ⟨mem_prod.2 ⟨a, i⟩, by simpa [eq_sub_of_add_eq' e] using m⟩, by simp⟩
    · rintro ⟨v, ⟨a, b⟩, rfl⟩
      exact ⟨a.1, Lin.Sub.mem_sup.2 ⟨_, a.2, f.app (Mat.fst.app v) - Mat.snd.app v, by simpa using b, by simp⟩⟩) c⁻¹ pδ
  have max (X : (⟨hi, lo, l, v⟩ : TorsionPair ..).Sub) : score w c lo (fun j => (Z ⊔ sub (A j)).comap f) X.val ≤ score w c lo (fun j => (Z ⊔ sub (A j)).comap f) N + c * δ := by
    have := best _ X.mem; unfold score; field_simp at this; linarith
  have near p {X} (x : X ≤ Q.mod p hi) : |score w c (Q.mod p lo) (fun j => Q.mod p ((Z ⊔ sub (A j)).comap f)) X -
      score (C p).mean c (Q.mod p lo) (fun y => (Q.mod p Z ⊔ sub (B p y)).comap f) X| ≤ c * δ := by
    have i : X.map f ≤ ball (-t) := map_le_iff.2 ((x.trans (by simpa using (Q.mod p).mono b)).trans (ball_le_comap ..))
    have z₁ : ball t ≤ Q.mod p Z := by simpa using (Q.mod p).mono z.1
    have e (A) : len X ((Q.mod p Z ⊔ A).comap f) = len (X.map f) (Q.mod p Z ⊔ A) := (len_map _ _ _ (i.trans_within (.trans_le (by simp) (le_sup_of_le_left z₁)))).symm
    simp only [score, Hom.map_comap, Hom.map_sup, IsScalingEmbedding.mod_sub, e, sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_pos pc]
    grw [s p _ _ i z₁ (by simpa using (Q.mod p).mono z.2)]
  obtain ⟨T, cT, oN⟩ := exists_lies N
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint u cT r d
  have mem : move g N ∈ Set.Icc lo hi := ⟨(Lies.fixed ol fix).ge.trans ((move g).mono mN.1), ((move g).mono mN.2).trans_eq (Lies.fixed oh fix)⟩
  refine ⟨_, mem, rN.move g, Lies.mono (Lies.image oN g) off.subset_compl_left, fun p => ⟨by simpa, fun y => ((Q.mod p).mono k).trans (by
    rw [Hom.map_comap]; exact comap_mono _ le_sup_left), ⟨(Q.mod p).mono mem.1, (Q.mod p).mono mem.2⟩, fun X x => ?_⟩⟩
  have inv {g : Equiv.Perm Site} (fix : ∀ s ∈ U, g s = s) (X) : score (C p).mean c (Q.mod p lo) (fun y => (Q.mod p Z ⊔ sub (B p y)).comap f) (move g X) =
      score (C p).mean c (Q.mod p lo) (fun y => (Q.mod p Z ⊔ sub (B p y)).comap f) X := by
    have e {J} (o : Lies U J) : len (move g X) J = len X J := by rw [← len_move g X, Lies.fixed o fix]
    have : Lies U (Q.mod p Z) := by simpa
    rw [score, score, e (J := Q.mod p lo) (by simpa)]; congr 3; funext y; exact e (J := (Q.mod p Z ⊔ sub (B p y)).comap f) (by sites)
  have fix' s (m : s ∈ U) : g⁻¹ s = s := Equiv.Perm.inv_eq_iff_eq.2 (fix s m).symm
  have y : move g⁻¹ X ∈ Set.Icc (Q.mod p lo) (Q.mod p hi) :=
    ⟨(Lies.fixed (by simpa) fix').ge.trans ((move _).mono x.1), ((move _).mono x.2).trans_eq (Lies.fixed (by simpa) fix')⟩
  rw [← inv fix' X, IsScalingEmbedding.mod_move, inv fix]
  have := score_mod_le w (Q.scales p) (T := ⟨hi, lo, l, v⟩) le pc.le max y
  rw [← score_mod_of_isScalingEmbedding w (Q.scales p) le (mN.2.trans_within v)] at this
  linarith [neg_le_of_abs_le (near p y.2), le_of_abs_le (near p ((Q.mod p).mono mN.2))]

theorem Common.exists_balanced {B : Family C Unit} {T : Q.F.Sub Unit} {μ} (m : Q.Mem B) (rT : Q.k T) (pμ : 0 < μ) (pθ : 0 < θ) (pT : 0 < rk T) (pe : 0 < e) (e₁ : e ≤ 1)
    (u : U.Countable) (r : R.Countable) (dR : Disjoint R U) (oB : ∀ p y, On U (B p y)) (oT : On U T) (le : ∀ p y, B p y ≤ Q.emb p T)
    (rank : ∀ p y, exc (Q.emb p T) (B p y) = μ) (q) (list : ∀ d ≥ 0, ∀ Λ ≤ twist (-d) (lat (Q.emb q T)),
      μ * (len Λ (ball 0) / rk T - e ^ 2 * d - c) ≤ (C q).mean fun y => len Λ (ball 0 ⊔ sub (B q y))) :
    ∃ (V : _) (φ : Q.F.Map Unit Unit) (X : _), Q.k φ.graph ∧ Q.k X ∧ U ⊆ V ∧ Disjoint R V ∧ On V φ.graph ∧ φ.range = T ∧ rk X = rk T ∧
      ∀ p, Balanced (C p).mean V (Q.emb p X) (fun y => ((Q.emb p).onMap φ).preimage (B p y)) μ θ (8 * e) := by
  obtain ⟨d, d₁, d₂⟩ : ∃ d, 2 * θ ≤ d ∧ 2 * |c| + e * θ ≤ e ^ 2 * d := ⟨_, le_max_left .., (div_le_iff₀' (by positivity)).1 (le_max_right ..)⟩
  have pd : 0 < d := by linarith
  have b : twist (-d) (lat T) ≤ ball (-d) := by simp [twist_lat]
  have sT := Q.ground.lat rT
  obtain ⟨Λ, mem, sΛ, oΛ, opt⟩ := Q.exists_optimal m 1 (Z := ball 0) (lo := lat T) (c := (1 + e) * (rk T / μ)) (ε := e * θ * rk T) d
    ⟨by gcongr, by gcongr; linarith⟩ (le_twist _ (by linarith)) (by simp) b (by simp) (by positivity) (by positivity) u r dR oB
    ⟨by simpa using Q.ground.lat (ι := Unit) (Class.top _), sT, sT.twist Q.ground _⟩
  simp only [comap_one, IsScalingEmbedding.mod_twist, IsScalingEmbedding.mod_lat, IsScalingEmbedding.mod_ball, div_one] at opt
  have wΛ : Λ ≲ ball 0 := (mem.2.trans b).trans_within (by simp)
  have sp : span Λ = T := le_antisymm (by simpa using span.mono mem.2) (by simpa using span.mono mem.1)
  have ls p : Q.mod p Λ ≤ sub (Q.emb p T) := by simpa [sp] using le_sub_span (Q.mod p Λ)
  have ln p : len (Q.mod p Λ) (ball 0) = len Λ (ball 0) := by simpa using (Q.scales p).len_mod Λ (ball 0)
  have vol : len Λ (ball 0) ≤ 3 * e * d * rk T := by
    have h := (opt q).max _ ⟨le_rfl, (opt q).mem.1.trans (opt q).mem.2⟩
    have z y : len (lat (Q.emb q T)) (ball 0 ⊔ sub (B q y)) = 0 := len_of_le ((lat_le_ball _).trans le_sup_left)
    simp only [score, len_self, z] at h
    rw [lat, inf_comm, len_inf_of_le (ls q)] at h
    grw [← list d pd.le _ (opt q).mem.2, ln, le_abs_self c] at h
    simp at h; field_simp at h
    exact le_of_mul_le_mul_left (by linear_combination h + rk T * d₂ + rk T * (e ^ 2 * d + |c|) * e₁) pe
  obtain ⟨φ, X, kφ, kX, oφ, oX, rX, f₁, f₂⟩ := sΛ.exists_basis Q.ground Unit (rk_le_card _) r
  obtain ⟨V, sV, cV, o₁, o₂⟩ : ∃ V ⊆ Rᶜ, V.Countable ∧ On (U ∪ V) φ.graph ∧ On (U ∪ V) X :=
    let ⟨_, a, b, c⟩ := On.exists_countable oφ; let ⟨_, a', b', c'⟩ := On.exists_countable oX
    ⟨_, Set.union_subset a a', b.union b', On.inr (On.inl c), On.inr (On.inr c')⟩
  have range : φ.range = T := by simpa [sp] using congr(span $f₂)
  rw [sp] at rX
  refine ⟨U ∪ V, φ, X, kφ, kX, by simp, by sites, o₁, range, rX, fun p => ?_⟩
  set ψ := (Q.emb p).onMap φ
  have act M : Q.mod p (φ.act M) = ψ.act (Q.mod p M) := by simp only [Lin.Map.act, Lin.Map.image, ψ, ← Hom.map_graph, Hom.map_relImage, IsScalingEmbedding.mod_sub]
  replace f₁ : ψ.act (lat (Q.emb p X)) = Q.mod p Λ := by simp [← f₁, act]
  replace f₂ : ψ.act (ball 0) = Q.mod p Λ := by simp [← f₂, act]
  have rψ : ψ.range = Q.emb p T := by simpa [sp] using congr(span $f₂)
  have oψ : On (U ∪ V) ψ.graph := by simpa using (Q.emb p).on o₁
  have pre y M : ψ.submodulePreimage (ψ.act M ⊔ sub (B p y)) = M ⊔ sub (ψ.preimage (B p y)) := by
    have : B p y = ψ.image (ψ.preimage (B p y)) := by rw [Lin.Map.image_preimage, rψ, inf_eq_right.2 (le p y)]
    conv_lhs => rw [this, ← act_sub, ← act_sup, preact_act]
    exact sup_eq_left.2 (le_sup_of_le_right (sub.mono (ψ.preimage_mono bot_le)))
  refine ⟨u.union cV, ⟨pμ, pθ, by simpa [rX], by positivity⟩, (Q.emb p).on o₂, fun y => by sites, fun y => by rw [← rank p y, ← rψ, excess_range₂],
    fun y => by rw [← pre, ← act_le_iff, f₁, f₂]; simp, fun S l => ?_⟩
  have i := l.trans (lat_le_ball _)
  have j := (act_mono ψ i).trans_eq f₂
  have o := opt p
  have w : Q.mod p Λ ≲ ball 0 := by simpa using (Q.scales p).mod_within_iff (Y := Λ) (Z := ball 0) |>.2 wΛ
  have w' := j.trans_within w
  have tw : ψ.act (ball θ) = twist θ (Q.mod p Λ) := by rw [act_ball, f₂]
  have a₁ := len_le_add_lost l (act_le_iff.1 tw.le)
  have v := j.trans_within (within_twist θ _)
  rw [← len_image ψ S _ v, ← len_image _ _ _ (f₁ ▸ within_twist ..), f₁, len_twist_self _ pθ.le w, len_lat_ball _ pθ.le] at a₁
  have a₂ := len_triangle (ψ.act S) (ψ.act S ⊓ ball (θ - d)) (twist θ (Q.mod p Λ))
  have a₃ := o.above (X := twist (-θ) (ψ.act S ⊓ ball (θ - d))) (by grw [j, ls]; simp [twist_lat, sub_eq_add_neg])
  have eq {N} (l : Q.mod p Λ ≤ N) : len (twist (-θ) (ψ.act S ⊓ ball (θ - d))) N = len (ψ.act S ⊓ ball (θ - d)) (twist θ N) := by
    rw [← len_twist θ _ _ ((twist_within ..).trans_le ((inf_le_of_left_le j).trans l))]; simp
  simp only [eq le_rfl, eq le_sup_left] at a₃
  have a₄ := (C p).mean.mono (f := fun y => len (ψ.act S ⊓ ball (θ - d)) (twist θ (Q.mod p Λ ⊔ (ball 0 ⊔ sub (B p y)))))
    (g := fun y => len S (ball θ ⊔ sub (ψ.preimage (B p y)))) (fun y => by
      rw [← pre, tw, ← len_image ψ S _ (v.trans_le le_sup_left)]; exact len_mono inf_le_left (by simp only [Hom.map_sup, twist_sub]; order))
    (bdd_len_of_twist θ fun _ => (twist θ).mono (by order)) (bdd_len θ)
  have a₅ : len (ψ.act S) (ball (θ - d)) ≤ 6 * e * θ * rk T := by
    have x := len_le_mul_gens (Y := Q.mod p Λ) (Z := ball (θ - d)) pθ.le (by grw [o.mem.2]; simp [twist_lat, sub_eq_add_neg])
    have y := mul_gens_le_len (Q.mod p Λ) (ball 0) (t := d - θ) (by linarith) w
    rw [← gens_twist (θ - d), ln] at y; simp at y
    refine (len_mono_left j _).trans (x.trans (le_of_mul_le_mul_left ?_ pd))
    have := gens_nonneg (Q.mod p Λ) (ball (θ - d))
    linear_combination 2 * θ * (y + vol) + θ * gens (Q.mod p Λ) (ball (θ - d)) * d₁
  have a₆ := (len_mono_left l (ball θ)).trans_eq (len_lat_ball _ pθ.le)
  simp only [IsScalingEmbedding.span_mod, sp, (Q.emb p).rk_eq, rX, len_self_inf] at a₁ a₂ a₆ ⊢
  grw [a₄] at a₃
  exact le_of_mul_le_mul_left (by linear_combination a₁ + a₂ + a₃ + a₅ + e * a₆ + 8 * e * θ * rk T * pe.le) (show 0 < 1 + e by positivity)

end SteinbergForms.Canonical
