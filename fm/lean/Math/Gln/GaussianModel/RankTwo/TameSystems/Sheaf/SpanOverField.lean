import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Sheaves.DivisionInOneField
import Gln.GaussianModel.MaassForms.Variety.Degree.SystemHeight

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset
noncomputable section

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {P R K K' T V X : Sys Ω} {N A W B Y D E : Ω.Sub Unit} {S : Set Site} {e e' η θ σ C Λ : ℝ} {j : ℕ}

def Sys.Valued (k : SubField Ω) (e : ℝ) (P K : Sys Ω) (W B Y : Ω.Sub Unit) : Prop :=
  ∃ (N A C : _) (S : Set Site), (On S W ∧ On S B ∧ On S Y) ∧ On Sᶜ N ∧ On Sᶜ A ∧ k C ∧ C ≤ N ⊓ W ∧
    exc C (A ⊔ Y) ≤ e * exc N A ∧ sys N A = P ∧ sys C (A ⊔ B) = K

namespace Sys.Valued
variable (h : Valued k e P K W B Y)
include h

theorem isSub : K.IsSub k (P * sys W B) := by
  obtain ⟨N, A, C, S, ⟨w, b, y⟩, n, a, c, l, -, rfl, rfl⟩ := h
  rw [sys_mul n a (by simpa) (by simpa)]
  exact isSub_sys c l _

theorem mono (l : e ≤ e') : Valued k e' P K W B Y :=
  let ⟨N, A, C, S, o, n, a, c, le, h, r⟩ := h
  ⟨N, A, C, S, o, n, a, c, le, h.trans (mul_le_mul_of_nonneg_right l (exc_nonneg ..)), r⟩

theorem sub (s : K'.IsSub k K) : Valued k e P K' W B Y := by
  obtain ⟨N, A, C, S, o, n, a, -, l, h, r, rfl⟩ := h
  obtain ⟨C', c, l', rfl⟩ := isSub_sys_iff.1 s
  exact ⟨N, A, C', S, o, n, a, c, l'.trans l, (excess_mono₃ l' le_rfl).trans h, r, rfl⟩

theorem mul (t : k T.source) : Valued k e (T * P) (T * K) W B Y := by
  obtain ⟨N, A, C, S, ⟨w, b, y⟩, n, a, c, l, h, rfl, rfl⟩ := h
  obtain ⟨U, M, E, ⟨w', b', y', n', a', c'⟩, m, f, rfl⟩ := Cut.exists_apart T fun U => On U W ∧ On U B ∧ On U Y ∧ On U N ∧ On U A ∧ On U C
  have p : Sᶜ ⊆ (S ∩ U)ᶜ := Set.compl_subset_compl.2 Set.inter_subset_left
  have q : Uᶜ ⊆ (S ∩ U)ᶜ := Set.compl_subset_compl.2 Set.inter_subset_right
  refine ⟨N ⊓ M, A ⊔ E, C ⊓ M, S ∩ U, ⟨On.inter w w', On.inter b b', On.inter y y'⟩, Class.inf _ (On.mono n p) (On.mono m q),
    Class.sup _ (On.mono a p) (On.mono f q), k.inf c (source_mem_sys.1 t), by order, ?_, by rw [mul_comm, sys_mul n' a' m f], ?_⟩
  · rw [sup_right_comm, excess_inf_sup_of_on_compl₂ c' (Class.sup _ a' y') m f, excess_inf_sup_of_on_compl₂ n' a' m f, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (exc_nonneg ..)
  · rw [mul_comm, sys_mul c' (Class.sup _ a' b') m f, sup_right_comm]

end Sys.Valued

namespace Varieties.Sheaf

def Below (k F : SubField Ω) (X Y : Sys Ω) : Prop := Sys.Covers k 0 Y X ∧ ∀ (h : Height k F) Λ, 0 ≤ Λ → h.tilt X Λ ≤ h.tilt Y Λ

theorem tiltHt_down (h : Height k F) (c : Cancel S ⊥ E) (m : c.In k.toClass) (e : k E) (a : F A) (o : On c.newᶜ A) (l : 0 ≤ Λ) :
    tiltHt Λ (h.emb (c.down A)) ≤ tiltHt Λ (h.emb A) / rk E := by
  let d := c.transport h.emb.toPHom 1 (m.mono h.le) (Class.bot _) (h.le e) (fun x o => by simpa using h.on x o) (Set.image_id S) (PHom.map_bot _) rfl
  have n : d.In Neutral := ⟨(congrArg (Neutral ·) (h.emb.toPHom.graph_onMap (h.le m.1))).mpr (h.neutral m.1), h.neutral m.2⟩
  obtain ⟨B, b, on, eq⟩ := exists_tiltHt' l (h.emb A)
  have o : On d.newᶜ (h.emb A) := by rw [show d.new = c.new from Set.image_id _]; exact h.on a o
  rw [← eq, ← show d.down (h.emb A) = h.emb (c.down A) from c.transport_down _ _ _ _ _ _ _ _ _ a]
  grw [tiltHt_le l (d.down_mem_class n (Class.bot _) b), d.ht_down_le n (Class.bot _) b (on _ o), d.dist_down_le (on _ o) o]
  rw [rk_bot, sub_zero, show rk (h.emb.toPHom E) = rk E from h.emb.rk_eq (h.le e), add_div, mul_div_assoc]

variable [Complete Ω]

theorem below_down (c : Cancel S ⊥ E) (s : S.Countable) (m : c.In k.toClass) (e : k E) (w : k W) (d : F D) (ow : On (S ∪ c.new)ᶜ W) (od : On c.newᶜ D) :
    exc W (c.down (E ⊓ W ⊓ D)) = exc (E ⊓ W) D / rk E ∧ Below k F (sys W (c.down (E ⊓ W ⊓ D))) (sys (E ⊓ W) D) := by
  have oe := c.off_new c.on_top
  have w' : On c.newᶜ W := On.mono ow (by simp)
  have o : On c.newᶜ (E ⊓ W ⊓ D) := by in_class
  have pos : 0 < rk E := by simpa using c.pos
  have eq : exc W (c.down (E ⊓ W ⊓ D)) = exc (E ⊓ W) D / rk E := by simp [c.excess_down_right_eq_div ow o, inf_comm W E]
  have le : c.down (E ⊓ W ⊓ D) ≤ W := (c.down_mono (by order)).trans_eq (c.down_off ow)
  refine ⟨eq, fun M x Λ l => ?_, fun h Λ l => ?_⟩
  · obtain ⟨U, P, Q, ⟨sub, ue, uw, ud, ux⟩, p, q, rfl⟩ := Cut.exists_apart M _ ((Site.eventually_subset (s.union c.countable)).and <|
      (eventually_on E).and <| (eventually_on W).and <| (eventually_on D).and (eventually_on (c.down (E ⊓ W ⊓ D))))
    obtain ⟨kp, -, r⟩ := Sys.over_sys.1 x
    have p' := On.mono p (Set.compl_subset_compl.2 sub)
    have q' := On.mono q (Set.compl_subset_compl.2 sub)
    have p'' : On c.newᶜ P := On.mono p' (by simp)
    have q'' : On c.newᶜ Q := On.mono q' (by simp)
    rw [zero_mul, add_zero, Sys.hull_mul_congr (A' := E ⊓ W ⊓ D) (k.inf e w) x.source l (by order), sys_mul uw ux p q, sys_mul (S := U) (by in_class) (by in_class) p q,
      Sys.hull_sys, Sys.hull_sys, excess_inf_sup_of_on_compl₂ uw ux p q, excess_inf_sup_of_on_compl₂ (S := U) (by in_class) (by in_class) p q, eq, Hulls.excess_self_inf₃]
    have i := isMinimiser (k.inf (k.inf e w) kp) l (E ⊓ W ⊓ D ⊔ Q)
    have om : On c.newᶜ (minimiser k Λ (E ⊓ W ⊓ P) (E ⊓ W ⊓ D ⊔ Q)) := on_minimiser l (by in_class) (by in_class)
    have : rawHull k Λ (W ⊓ P) (c.down (E ⊓ W ⊓ D) ⊔ Q) ≤ rawHull k Λ (E ⊓ W ⊓ P) (E ⊓ W ⊓ D ⊔ Q) / rk E := by
      rw [← c.down_sup_off o q' (by simp [inf_assoc]), ← c.down_off (Class.inf _ ow p'), ← c.down_inf_source (W ⊓ P), Cut.pow_unit, inf_comm _ E, ← inf_assoc]
      grw [rawHull_le l (m.down (Class.bot _) i.mem), c.excess_down_le (by in_class) om, c.excess_down_le om (by in_class), i.eq]
      rw [rk_bot, sub_zero, add_div, mul_div_assoc]
    have := exc_nonneg (E ⊓ W) D
    grw [‹rawHull _ _ _ _ ≤ _›]
    exact le_of_eq (by field_simp)
  · have f : F (E ⊓ W ⊓ D) := F.inf (h.le (k.inf e w)) d
    have f' := (m.mono h.le).down (Class.bot _) f
    rw [h.tilt_sys (h.le w) f', h.tilt_sys (h.le (k.inf e w)) d, ← PHom.map_inf _ (h.le w) f', inf_eq_right.2 le, ← PHom.map_inf _ (h.le (k.inf e w)) d, eq]
    have := exc_nonneg (E ⊓ W) D
    grw [tiltHt_down h c m e f o l]
    exact le_of_eq (by field_simp)

def Twisted (e : ℝ) (P R : Sys Ω) (W B Y : Ω.Sub Unit) : Prop := ∃ (N A D : _) (S : Set Site), (S.Countable ∧ On S W ∧ On S B ∧ On S Y) ∧
  On Sᶜ N ∧ On Sᶜ A ∧ A ⊔ B ≤ D ∧ exc N A * (exc W Y - e) + exc (N ⊓ Y) D ≤ exc (N ⊓ W) D ∧ sys N A = P ∧ sys (N ⊓ W) D = R

theorem twisted (h : Sys.Valued k e P K W B Y) (lo : B ≤ Y) (hi : Y ≤ W) :
    ∃ M E C : Ω.Sub Unit, (k C ∧ C ≤ M) ∧ sys M E = P * sys W B ∧ sys C E = K ∧ Twisted e P (sys M (E ⊔ C)) W B Y := by
  obtain ⟨N, A, C, S, ⟨w, b, y⟩, n, a, c, l, h, rfl, rfl⟩ := h
  obtain ⟨U, u, w', b', y'⟩ := Site.exists_large ((eventually_on W).and ((eventually_on B).and (eventually_on Y)))
  have p : Sᶜ ⊆ (S ∩ U)ᶜ := Set.compl_subset_compl.2 Set.inter_subset_left
  refine ⟨_, _, C, ⟨c, l⟩, (sys_mul n a (by simpa) (by simpa)).symm, rfl, N, A, _, S ∩ U,
    ⟨u.mono Set.inter_subset_right, On.inter w w', On.inter b b', On.inter y y'⟩, On.mono n p, On.mono a p, le_sup_left, ?_, rfl, rfl⟩
  have := excess_mono₃ (le_refl (N ⊓ W)) (show A ⊔ B ⊔ C ⊔ N ⊓ Y ≤ A ⊔ Y ⊔ C by order)
  rw [Hulls.exc_sup_eq_sub_of_le l, Hulls.exc_sup_eq_sub_of_le (inf_le_inf_left N hi), excess_inf_sup_of_on_compl₂ n a (by simpa) (by simpa)] at this
  linarith

theorem Twisted.mul (h : Twisted e P R W B Y) (T : Sys Ω) : Twisted e (P * T) (R * T) W B Y := by
  obtain ⟨N, A, D, S, ⟨s, w, b, y⟩, n, a, l, h, rfl, rfl⟩ := h
  obtain ⟨U, M, E, ⟨sub, un, ua, ud⟩, m, f, rfl⟩ := Cut.exists_apart T _
    ((Site.eventually_subset s).and <| (eventually_on N).and <| (eventually_on A).and (eventually_on D))
  have nw : On U (N ⊓ W) := by sites
  refine ⟨N ⊓ M, A ⊔ E, D ⊔ E, S, ⟨s, w, b, y⟩, by sites, by sites, by order, ?_, (sys_mul un ua m f).symm, by rw [sys_mul nw ud m f, inf_right_comm]⟩
  rw [inf_right_comm N M, inf_right_comm N M, excess_inf_sup_of_on_compl₂ un ua m f, excess_inf_sup_of_on_compl₂ nw ud m f, excess_inf_sup_of_on_compl₂ (by sites) ud m f]
  linarith [mul_le_mul_of_nonneg_right h (exc_nonneg M E)]

theorem Twisted.cut (h : Twisted e P R W B Y) (r : k.Rich) (sw : k.Swaps F) (kf : k ≤ F) (p : P.Over k F) (x : R.Over k F) (kw : k W) (lo : B ≤ Y) (hi : Y ≤ W)
    (v : k V.source) (cut : Sys.IsCut k V j η X P) (η0 : 0 ≤ η) (pos : 0 < σ) (eq : X.rank / P.rank = σ) (fail : |(1 - V.rank) ^ j - σ| ≤ θ * σ)
    (small : η ≤ θ * σ) (share : P.rank * exc W B ≤ C * R.rank) : ∃ K Z, Sys.IsCut k V j (η * C) K R ∧ (1 - 3 * θ * C) * σ * R.rank ≤ K.rank ∧
      F Z ∧ B ≤ Z ∧ Z ≤ W ∧ Below k F (sys W Z) K ∧ |exc W Z - R.rank / P.rank| ≤ 3 * θ * exc W B ∧ exc Z Y ≤ e + 2 * (3 * θ * exc W B) := by
  obtain ⟨N, A, D, S, ⟨s, w, b, y⟩, n, a, l, h, rfl, rfl⟩ := h
  obtain ⟨kn, f, q⟩ := Sys.over_sys.1 p
  have d := (Sys.over_sys.1 x).2.1
  obtain ⟨J, K, knife, off, c, o, z, rank⟩ := Printed.Sheaves.exists_complement r sw f v s n a cut D
  simp only [Sys.rank_sys] at eq share ⊢
  rw [← rank, div_eq_iff q.ne'] at eq
  have k0 : 0 < rk K := by rw [eq]; positivity
  have θ0 : 0 ≤ θ := nonneg_of_mul_nonneg_left (η0.trans small) pos
  have i {Z : Ω.Sub Unit} (z : On S Z) (l) := On.indep_compl z (off l).1
  have all {Y : Ω.Sub Unit} (h : ∀ l, Indep Y (J l)) : Indep Y (univ.inf J) := Cut.indep_inf fun l _ => h l
  have key {Z : Ω.Sub Unit} (oz : On S Z) (le : Z ≤ W) : |exc (K ⊓ Z) D / rk K - exc (N ⊓ Z) D / exc N A| ≤ 3 * θ * exc W B := by
    have ⟨h₁, h₂⟩ := Growth.rk_mul_excess_le_quotient (inf_le_inf_right Z c.le) l ((all c.source).inf_left (all (i oz))) ((all c.kernel).sup_left (all (i b))) (all (off · |>.2))
    have oj : On Sᶜ (univ.inf J) := Finset.inf_induction (Class.top _) (fun _ a _ b => Class.inf _ a b) fun l _ => (off l).1
    have bd := excess_mono₃ (le_refl (N ⊓ Z)) l
    rw [← compl_compl S] at b oz
    simp only [sup_right_comm A B, excess_inf_sup_of_on_compl₂ o (Class.sup _ a oj) oz b, excess_inf_sup_of_on_compl₂ n a oz b, excess_inf_sup_of_on_compl₂ o a oz b, knife.rk_inf, card_univ, Fintype.card_fin] at h₁ h₂ bd
    rw [excess_eq_rank_sub_rank_inf₂ K A, z, rk_bot, eq] at h₂
    obtain ⟨t, t0, e⟩ : ∃ t ≥ 0, exc (N ⊓ Z) D = exc N A * t := ⟨_, div_nonneg (exc_nonneg ..) q.le, (mul_div_cancel₀ _ q.ne').symm⟩
    rw [e] at h₁ h₂ bd ⊢
    have m := mul_nonneg q.le (exc_nonneg Z B)
    have f := mul_le_mul fail bd (by positivity) (by positivity)
    rw [← abs_of_nonneg (mul_nonneg q.le t0), ← abs_mul, abs_le] at f
    grw [← excess_mono₃ le (le_refl B)]
    rw [mul_div_cancel_left₀ _ q.ne', div_sub' k0.ne', abs_div, abs_of_pos k0, div_le_iff₀ k0, abs_le, eq]
    constructor <;> linarith [mul_le_mul_of_nonneg_right c.excess_le_of_isCut (exc_nonneg Z B), mul_le_mul_of_nonneg_right small m, f.1, f.2,
      mul_le_mul_of_nonneg_right (le_of_abs_le fail) m, mul_nonneg η0 m]
  obtain ⟨U, sub, u, ou⟩ : ∃ U ⊆ Sᶜ, U.Countable ∧ On U K := let ⟨U, a, b, c⟩ := o; ⟨U, a, b, U, le_rfl, b, c⟩
  obtain ⟨U', u', od, -⟩ := Sys.exists_sites D D
  obtain ⟨γ, m, new⟩ := r.exists_cancel (Class.bot _) c.const (bot_lt_iff_ne_bot.2 (by rintro rfl; simp at k0)) u (Class.bot _) ou (s.union u')
  have away {Z : Ω.Sub Unit} (z : On S Z) : On (U ∪ γ.new)ᶜ Z :=
    On.mono z fun x h g => g.elim (sub · h) fun g => Set.disjoint_left.1 new g (.inl h)
  have od : On γ.newᶜ D := On.compl od (new.mono_right Set.subset_union_right)
  have down {Z : Ω.Sub Unit} (z : On S Z) (le : Z ≤ W) : exc Z (γ.down (K ⊓ W ⊓ D)) = exc (K ⊓ Z) D / rk K := by
    rw [γ.excess_down_right_eq_div (away z) (Class.inf _ (Class.inf _ (γ.off_new ou) (On.mono (away w) (by simp))) od)]
    simp [inf_comm Z K, Hulls.excess_inf_right_of_le₂ (inf_le_inf_left K le)]
  have g := c.mul (B := B) kn kw (by clear off away down key i all; sites) (i w) (i b)
  refine ⟨_, γ.down (K ⊓ W ⊓ D), ((g.quot (k.inf kn kw) (inf_le_of_right_le l) (off · |>.2)).mono ?_).sys knife (by simp), ?_,
    (m.mono kf).down (Class.bot _) (F.inf (kf (k.inf c.const kw)) d), ?_, (γ.down_mono (by order)).trans_eq (γ.down_off (away w)),
    (below_down γ u m c.const kw d (away w) od).2, down w le_rfl ▸ key w le_rfl, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left share η0]
  · have := (abs_le.1 (key w le_rfl)).1
    rw [eq] at this
    rw [Sys.rank_sys]; field_simp at this
    linarith [mul_le_mul_of_nonneg_left share (mul_nonneg θ0 pos.le)]
  · rw [← γ.down_off (away b), ← γ.down_inf_source B, Cut.pow_unit]
    exact γ.down_mono (le_inf (le_inf inf_le_right (inf_le_of_left_le (lo.trans hi))) (inf_le_of_left_le (le_sup_right.trans l)))
  · have p := (abs_le.1 (key w le_rfl)).1
    have p' := (abs_le.1 (key y hi)).2
    have le : γ.down (K ⊓ W ⊓ D) ≤ W := (γ.down_mono (inf_le_left.trans inf_le_right)).trans_eq (γ.down_off (away w))
    have := div_le_div_of_nonneg_right h q.le
    rw [add_div, mul_div_cancel_left₀ _ q.ne', exc, sup_eq_left.2 hi] at this
    rw [← down w le_rfl, exc.eq_1 W (γ.down _), sup_eq_left.2 le] at p
    rw [← down y hi, exc.eq_1 Y, sup_comm] at p'
    rw [exc.eq_1 _ Y]
    linarith

end Varieties.Sheaf
end
end Maass
