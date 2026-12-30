import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.RiemannRoch.KernelTransfer
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.RiemannRoch.Slopes

noncomputable section
namespace QuaternionForms.Global.Export
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Lin.Sub Filter Topology Basic
open Set (range)
open GaussianFoundations.Sheaf (sheaf)
variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {ι κ : Type} [Finite ι] [Finite κ] {X Y : Λ.Sub ι}
  {j k w : ℕ} {P Q : Profile Z} {g : 𝔖} {ε : ℝ}

theorem Basic.values_Γ (c : Curve Λ Z) (a : c.Alg X) (b : Bdl X) (o : On c.σ.sitesᶜ X) (p : 0 < ε) :
    ∀ᶠ β : Profile Z in Profile.thin 1, ∀ k, exc (c.σ.Γ k (sheaf X)) ((c.K k β).left ι ⊔ X.right _) ≤ ε * β.mass := by
  obtain ⟨δ, q, h⟩ := c.exists_drift_le a p
  filter_upwards [Profile.thin_subset (Metric.ball_mem_nhds (1 : Z) q), Profile.thin_lt 1 q] with β s l k
  obtain ⟨y, f, e, d, d'⟩ := (Curve.fine.and <| (c.excMod_graph_le a a (isProfile β) fun σ z =>
    h _ (by rw [← dist_inv_inv, inv_inv, inv_one]; exact s (subset_tsupport _ z.ne')) _ (l σ).le).and <|
    (c.eventually_dom a).and (c.eventually_dom (c.alg_of_const (c.σ.const_Γ k (sheaf X))))).exists
  have r := f.regular (isProfile β)
  have m := f.dom_K (isProfile β) k
  have := c.σ.vanLaws.layer (c.σ.dom_sheaf (c.reg_of_alg a) o) (y.const X) (y.on o) c.C.regularLaws.zero r r.nonneg k
  rw [Graphs.excMod_eq r.integrable r.nonneg b (c.C.bundle_of_constant (y.const X))] at e
  rw [← y.emb.exc_apply_apply d' (by in_class), y.emb.map_sup (by in_class) (by in_class), PHom.map_left _ m, PHom.map_right _ d, β.mass_eq]
  refine le_trans ?_ e
  simpa [y.map_const (c.σ.const_Γ k (sheaf X)), f.apply_K (isProfile β)] using this

theorem Basic.isBundle_frame_kernel {c : Curve Λ Z} (f : GaussianFoundations.Rules.Frame c) {α} (h : c.square.Fin α) : Bdl (c.K f.k α) :=
  f.packing.bundle_of_bundle_pack (c.C.neutral f.const) (f.indep (f.off (c.on_K ..))) (f.factor.bundle_kernel_of_finite h)

namespace Model
variable (M : Model N)

theorem exists_mild (h : P ⋐ Q) : ∃ A, M.Mild A ∧ P ⋐ A ∧ A ⋐ Q := by
  obtain ⟨B, b, c⟩ := h.exists_between
  obtain ⟨⟨U, η⟩, ⟨⟨-, u⟩, p⟩, s⟩ := B.hasBasis_nhds.eventually_iff.1 b.eventually_right
  obtain ⟨A, t, l, m⟩ := M.curve.square.energy.exists_tame_le B.continuous B.compact B.nonneg (half_pos p)
  exact ⟨⟨A, t.2, t.nonneg, t.compact⟩, t.1, s ⟨(GaussianFoundations.Zeros.tsupport_subset_of_le t.nonneg l).trans u,
    fun σ => abs_lt.2 ⟨by dsimp at *; linarith [m σ], by dsimp at *; linarith [l σ]⟩⟩, c.mono l le_rfl⟩

theorem on_K (k P) : On (range M.frame) (M.K k P) := rel_on (M.rel_K k P) (On.mono (M.curve.on_K ..) M.sites)

theorem swap_range : M.swap '' range M.frame ⊆ (range M.frame)ᶜ := by
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ ⟨j, e⟩; exact Laurent.Frame.apart_frame.1 M.apart j i e

theorem off_K (k P) : M.Off (perm M.swap (M.K k P)) := On.mono (On.image (M.on_K k P) _) M.swap_range
theorem rk_K (k P) : rk (M.K k P) = max (k - P.mass) 0 := by rw [rel_rk (M.rel_K k P), M.curve.rk_K (isProfile P), P.mass_eq]

theorem K_sup (k P Q) : M.K k (P ⊔ Q) = M.K k P ⊓ M.K k Q := by
  obtain ⟨A, a⟩ := M.rel_K k P; obtain ⟨B, b⟩ := M.rel_K k Q
  exact rel_unique (M.rel_K ..) ⟨A ⊓ B, by rw [Hom.map_inf, a.1, b.1]; exact (M.curve.K_sup (isProfile P) (isProfile Q) k).symm, by simp [a, b]⟩

theorem K_anti (k) : Antitone (M.K k) := fun P Q l => by rw [← sup_eq_right.2 l, K_sup]; simp

theorem comap_K (h : j ≤ k) (P) : (M.K k P).comap (.widen h) = M.K j P :=
  let ⟨A, a⟩ := M.rel_K k P; rel_unique ⟨A.comap (.widen h), by simp [a, Curve.comap_widen_K], by simp [a]⟩ (M.rel_K ..)

theorem perm_K (e : g • M.frame = M.frame) (k P) : perm g (M.K k P) = M.K k P :=
  On.fixed (M.on_K k P) (Set.forall_mem_range.2 (Laurent.Frame.smul_eq_iff.1 e))

theorem frequently_jets (n : 0 < k) (p : 0 < ε) : ∃ᶠ β : Profile Z in Profile.thin 1,
    Bdl (M.K k β) ∧ rk (M.K k β) = k - β.mass ∧ SlopesLe 0 ⊥ (M.K k β) (-β.mass) ∧ h0 (M.K k β) ⊤ (-k) ≤ ε * β.mass := by
  obtain ⟨f, rfl, -⟩ := GaussianFoundations.Rules.exists_frame M.curve n Set.countable_empty
  refine (Profile.hasBasis_thin 1).frequently_iff.2 fun ⟨V, η⟩ ⟨v, q⟩ => ?_
  obtain ⟨δ, r, s⟩ := Metric.nhds_basis_closedBall.mem_iff.1 v
  obtain ⟨α, ⟨m, -, h⟩, d, d'⟩ := ((f.factor.jets f.factor.width_pos le_rfl p).and
    ((M.curve.square.eventually_diagonal r).and (M.curve.square.eventually_diagonal (half_pos q)))).exists
  let β : Profile Z := ⟨α, d.continuous, d.1.1.1, d.1.1.3⟩
  have e : β.mass = GaussianFoundations.Rules.mass α := β.mass_eq
  have i := f.indep (f.off (M.curve.on_K f.k α))
  have b : Bdl (M.curve.K f.k α) := isBundle_frame_kernel f d.fin
  have b' := (isBundle_of_rel (M.rel_K f.k β)).2 b
  have z := f.factor.h0_K_comass d.fin.1
  have e₁ := f.packing.h0_pack (M.curve.C.neutral f.const) (isSubbundlePair_bot b) (GaussianFoundations.Rules.comass α) (by simp) i
  have e₂ := f.packing.h0_pack (M.curve.C.neutral f.const) (isSubbundlePair_top b) (-f.k) i (by simp)
  rw [f.packing.packs.pack_bot] at e₁; rw [f.packing.packs.pack_top] at e₂; rw [f.factor.T_width, inf_top_eq] at h
  refine ⟨β, ⟨Profile.mass_pos.1 (e ▸ d.mass_pos), (closure_minimal (fun _ => d.thin.near) Metric.isClosed_closedBall).trans s,
    fun σ => (d'.1.2 σ).trans_lt (half_lt_self q)⟩, b', by rw [rk_K, e]; exact max_eq_left (sub_nonneg.2 m), ?_, ?_⟩
  · refine (slopesLe_iff (isSubbundlePair_bot b')).2 ((rel_h0 ⟨⊥, by simp⟩ (M.rel_K f.k β) (isSubbundlePair_bot b) _).trans (le_of_eq ?_))
    rw [e]; simpa [n.ne', d.comass, β] using e₁.symm.trans z
  · refine (rel_h0 (M.rel_K f.k β) ⟨⊤, by simp⟩ (isSubbundlePair_top b) _).trans ((div_le_div_iff_of_pos_right f.pos).1 ?_)
    rw [e, mul_div_assoc]; exact le_trans (by simp [β]) (e₂.symm.trans_le h)

variable {M} {S S' : Λ.Sub (Fin k × ι)}

theorem indep_K (o : M.Off X) (k P) : Indep (M.K k P) X := On.indep_compl (M.on_K k P) o

namespace Values

theorem of_le (h : S ≤ X.right _) : M.Values S X := fun _ p =>
  .of_forall fun β => (excess_eq_zero₂.2 (le_sup_of_le_right h)).trans_le (mul_nonneg p.le β.mass_nonneg)

theorem of {U : Λ.Sub (Fin w × κ)} {Y} (h : M.Values S X)
    (l : ∀ β, exc U ((M.K w β).left κ ⊔ Y.right _) ≤ exc S ((M.K k β).left ι ⊔ X.right _)) : M.Values U Y :=
  fun ε p => (h ε p).mono fun β => (l β).trans

theorem mono (h : M.Values S X) (s : S' ≤ S) (x : X ≤ Y) : M.Values S' Y := h.of fun _ => by gcongr

theorem sup (h : M.Values S X) (h' : M.Values S' X) : M.Values (S ⊔ S') X := fun ε p => by
  filter_upwards [h _ (half_pos p), h' _ (half_pos p)] with β a b using (excess_sup_le₂ ..).trans (by linarith)

theorem inf (h : M.Values S X) (h' : M.Values S Y) (x : M.Off X) (y : M.Off Y) : M.Values S (X ⊓ Y) := fun ε p => by
  filter_upwards [h _ (half_pos p), h' _ (half_pos p)] with β a b
  have := isProduct_tens.flip.layer_inf (b := ⊤) Indep.top_left (indep_K x k β) Indep.top_left (indep_K y k β) le_top
  simp only [tens_top, top_tens] at this
  exact this ▸ (excess_inf_le₂ ..).trans (by linarith)

theorem map (h : M.Values S X) (f : Mat ι κ) : M.Values (S.map (f.right _)) (X.map f) := h.of fun _ =>
  le_trans (excess_mono₃ le_rfl (by rw [Lin.Sub.map_sup, right_map]; exact sup_le_sup_right (map_le_iff.2 (left_le_comap ..)) _)) (excess_map_le₃ ..)

theorem comap (h : M.Values S X) (x : M.Off X) (f : Mat κ ι) : M.Values (S.comap (f.right _)) (X.comap f) := by
  have a : M.Values ((S.comap (f.right _)).map ((Mat.pair (1 : Mat κ κ) f).right _)) (X.comap .snd) := by
    refine (((h.map .inr).mono le_rfl (map_le_iff.2 fun _ => by simp)).sup (of_le le_rfl)).mono (map_le_iff.2 fun u m => ?_) le_rfl
    exact mem_sup_iff_sub.2 ⟨_, mem_map_of_mem _ m, by simp⟩
  refine ((a.inf (Y := ker (f.comp .fst - .snd)) (of_le (map_le_iff.2 fun _ _ => by simp [Mat.sub_app])) (by in_class) (by in_class)).map .fst).mono
    (fun u m => mem_map.2 ⟨_, mem_map_of_mem _ m, by simp⟩) (map_le_iff.2 fun u => ?_)
  simp +contextual [sub_eq_zero, Mat.sub_app]

theorem copy (h : M.Values S X) (e : g • M.frame = M.frame) : M.Values (perm g S) (perm g X) :=
  h.of fun _ => by rw [← (perm g).excess_hom_eq S]; simp [M.perm_K e]

theorem widen_iff (l : k ≤ w) (o : M.Off X) : M.Values (S.map ((Mat.widen l).left ι)) X ↔ M.Values S X := by
  let r : Mat (Fin w) (Fin k) := .pull (Fin.castLE l)
  refine ⟨fun h => h.of fun β => ?_, fun h => h.of fun β => le_trans (excess_mono₃ le_rfl ?_) (excess_map_le₃ ..)⟩
  · have e := isProduct_tens.layer_inf (b := ⊤) (a' := Lin.Sub.map (.widen l) ⊤) Indep.top_right (indep_K o w β) Indep.top_right (by indep) le_top
    simp only [tens_top, top_tens, sup_comm (X.right _)] at e
    have z : S.map ((Mat.widen l).left ι) ≤ (Lin.Sub.map (.widen l) ⊤).left ι ⊔ X.right _ := le_sup_of_le_left (by rw [left_map]; gcongr; simp)
    refine le_trans ?_ ((excess_inf_le₂ ..).trans_eq (add_eq_left.2 (excess_eq_zero₂.2 z)))
    refine le_trans (excess_mono₃ (fun u m => mem_map.2 ⟨_, mem_map_of_mem _ m, by simp [r]⟩) ?_) (excess_map_le₃ (r.left ι) ..)
    rw [← e, Lin.Sub.map_sup, ← left_map, inf_comm, ← map_comap_eq, comap_K]
    exact sup_le_sup (left_mono (map_le_iff.2 (map_le_iff.2 fun _ => by simp [r]))) (map_le_iff.2 (right_le_comap ..))
  · rw [Lin.Sub.map_sup, ← left_map]
    exact sup_le_sup (left_mono (map_le_iff.2 (M.comap_K l β).ge)) (map_le_iff.2 (right_le_comap ..))

theorem rk_map_le (h : M.Values S X) (n : Neutral S) (b : Bdl X) (o : M.Off X) (f : Mat ι κ) :
    rk (S.map (f.right _)) ≤ h0 ⊥ X k - h0 ⊥ (X ⊓ ker f) k := by
  have q : IsSubbundlePair ⊥ (X ⊓ ker f) := isSubbundlePair_bot (by in_class)
  obtain rfl | pos := k.eq_zero_or_pos
  · exact (rk_le_card _).trans (by simpa using h0_sub_le q ⟨q.2, b, inf_le_left⟩ 0)
  refine le_of_forall_pos_le_add fun η p => ?_
  obtain ⟨u, l, t⟩ := ((eventually_le_atBot (k : ℝ)).and ((tendsto_h0 (isSubbundlePair_top b)).eventually_le_const (half_pos p))).exists
  obtain ⟨ε, p', e⟩ := exists_pos_mul_lt (half_pos p) (3 * Nat.card ι + (k - u))
  obtain ⟨β, ⟨c, r, s, j⟩, v, m, m'⟩ := ((M.frequently_jets pos p').and_eventually
    ((h ε p').and ((Profile.tendsto_mass_thin 1).eventually (Ioc_mem_nhdsGT p')))).exists
  have key := rk_image_le c b (bundle_step q (-k)) (indep_K o ..) (indep_K (on_step q (by simp) (by in_class) _) ..) r m.le s n f (step_le q _) (sub_nonneg.2 l)
  have st := h0_step q (-k)
  simp only [sub_sub_cancel, neg_neg, ht_bot, rk_bot] at key st
  have := sub_nonneg.2 l
  refine le_of_mul_le_mul_left ?_ m
  rw [st]; linear_combination key + (Nat.card ι : ℝ) * j + (k - u) * v + β.mass * t + β.mass * e.le + 2 * β.mass * Nat.card ι * m'

theorem rk_le (h : M.Values S X) (n : Neutral S) (b : Bdl X) (o : M.Off X) : rk S ≤ h0 ⊥ X k := by
  have := h.rk_map_le n b o (1 : Mat ι ι)
  rwa [rk_map_eq (by simp), Lin.Sub.ker, comap_one, inf_bot_eq, h0_self Bdl.bot, sub_zero] at this

end Values
end Model
end QuaternionForms.Global.Export
