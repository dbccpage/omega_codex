import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.RiemannRoch.Values

noncomputable section
namespace QuaternionForms.Global.Export
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Lin.Sub Filter Topology Basic
open Set (range)
open GaussianFoundations.Sheaf (sheaf sat)
variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {ι κ : Type} [Finite ι] [Finite κ] {X Y : Λ.Sub ι}
  {j k w : ℕ} {P Q : Profile Z} {g : 𝔖}

theorem Basic.exists_move_off {T A : Set Site} (b : Bdl X) (o : On Tᶜ X) (c : T.Countable) (a : A.Countable) : ∃ g : 𝔖, perm g X = X ∧ g '' A ⊆ Tᶜ :=
  (Sheaf.Lies.exists_move (Sheaf.lies_sheaf o) c disjoint_compl_left a).imp fun _ h =>
    ⟨by simpa only [Sheaf.sat_move, Sheaf.sat_sheaf b] using congrArg (sat ·) h.1, h.2.subset_compl_left⟩

namespace Model
variable {M : Model N} {S : Λ.Sub (Fin k × ι)}

namespace IsSections

theorem of_neutral (n : Neutral X) : M.IsSections (X.right (Fin k)) X :=
  ⟨Class.right _ n, .of_le le_rfl, by simp [h0_neutral (Class.bot _) n bot_le]⟩

theorem copy (h : M.IsSections S X) (b : Bdl X) (e : g • M.frame = M.frame) : M.IsSections (perm g S) (perm g X) :=
  ⟨by simpa using h.1, h.2.copy e, by simpa using (h0_perm g (isSubbundlePair_bot b) k).trans_le h.3⟩

theorem prod {Y : Λ.Sub κ} {U} (h : M.IsSections S X) (h' : M.IsSections U Y) (x : Bdl X) (y : Bdl Y) :
    M.IsSections (S.map (Mat.inl.right _) ⊔ U.map (Mat.inr.right _)) (X.prod Y) := by
  refine ⟨Class.sup _ (Neutral.map h.1) (Neutral.map h'.1),
    ((h.2.map _).mono le_rfl (by simp [map_inl])).sup ((h'.2.map _).mono le_rfl (by simp [map_inr])), ?_⟩
  rw [← map_copair_prod, rk_map_eq (by simp [funext_iff, forall_and]), rk_prod]
  simpa using (h0_prod (isSubbundlePair_bot x) (isSubbundlePair_bot y) k).trans_le (add_le_add h.3 h'.3)

theorem comap (h : M.IsSections S X) (b : Bdl X) (o : M.Off X) (f : Mat κ ι) : M.IsSections (S.comap (f.right _)) (X.comap f) := by
  refine ⟨Neutral.comap h.1, h.2.comap o f, ?_⟩
  have p := (of_neutral (M := M) (k := k) (Neutral.top (ι := κ))).prod h Bdl.top b
  generalize e : ((⊤ : Λ.Sub κ).right (Fin k)).map (Mat.inl.right (Fin k)) ⊔ S.map (Mat.inr.right _) = U at p
  have h₁ := p.2.rk_map_le p.1 (by in_class) (by in_class) (f.comp .fst - .snd)
  have h₂ := h0_comap_le (.pair 1 f) (isSubbundlePair_bot (Y := Lin.Sub.prod ⊤ X ⊓ ker (f.comp .fst - .snd)) (by in_class)) k
  rw [show Lin.Sub.comap (.pair 1 f) (⊥ : Λ.Sub _) = ⊥ by ext x; simp +contextual [← Sum.elim_zero_zero, Sum.elim_eq_iff],
    show Lin.Sub.comap (.pair 1 f) (Lin.Sub.prod ⊤ X ⊓ ker (f.comp .fst - .snd)) = X.comap f by ext; simp] at h₂
  have h₃ : U ⊓ ker ((f.comp .fst - .snd).right _) ≤ (S.comap (f.right _)).map ((Mat.pair 1 f).right _) := by
    have l : U ≤ S.comap (Mat.snd.right _) := e ▸ sup_le (map_le_iff.2 fun _ => by simp) (map_le_iff.2 fun _ => by simp)
    intro u ⟨m, z⟩
    replace z : ∀ a i, f.app (fun j => u (a, .inl j)) i = u (a, .inr i) := by simpa [funext_iff, sub_eq_zero] using z
    exact mem_map.2 ⟨fun q => u (q.1, .inl q.2), by simpa [z] using l m, by simp [funext_iff, z]⟩
  linarith [(rk_mono h₃).trans (rk_map_le ..), rk_exact ((f.comp .fst - .snd).right _) U, p.3]

theorem le_iff {U} (h : M.IsSections S X) (b : Bdl X) (o : M.Off X) (n : Neutral U) : U ≤ S ↔ M.Values U X :=
  ⟨fun l => h.2.mono l le_rfl, fun v => right_eq_sup.1 (eq_of_le_of_rk_le le_sup_right (((v.sup h.2).rk_le (Class.sup _ n h.1) b o).trans h.3))⟩

theorem of_rel {X'} (r : M.span.Rel X' X) (s : M.span.Rel (M.curve.σ.Γ k (sheaf X')) S) (a : M.curve.Alg X') (b : Bdl X') (o : On M.curve.σ.sitesᶜ X') :
    M.IsSections S X := by
  refine ⟨rel_neutral s (M.curve.C.neutral (M.curve.σ.const_Γ ..)), fun ε p => (values_Γ M.curve a b o p).mono fun β h => le_of_eq_of_le ?_ (h k), ?_⟩
  · obtain ⟨A, e, e'⟩ := M.rel_K k β
    obtain ⟨B, f, rfl⟩ := s
    obtain ⟨C, rfl, rfl⟩ := r
    rw [← e', ← f, curve, ← e]; simp only [← Lax.map_left, ← Lax.map_right, ← Hom.map_sup, Emb.excess_hom_eq]
  · rw [rel_rk s, M.curve.σ.rk_Γ (M.curve.σ.dom_sheaf (M.curve.reg_of_alg a) o), Sheaf.H0_bot_sheaf b]
    exact rel_h0 ⟨⊥, by simp⟩ r (isSubbundlePair_bot b) _

end IsSections

namespace Good

theorem copy (h : M.Good X) (g) : M.Good (perm g X) :=
  let ⟨a, s⟩ := h.3; ⟨by simpa using h.1, N.field.perm_mem g h.2, a * g⁻¹, by simpa only [perm_mul, perm_inv_perm] using s⟩

theorem sections (h : M.Good X) (o : M.Off X) (k) : M.IsSections (M.Γ k X) X := by
  obtain ⟨g, p, s⟩ := h.3
  obtain ⟨S, s⟩ := s k
  obtain ⟨T, l, c, t⟩ := On.exists_countable (On.inter p (On.image o g))
  obtain ⟨a, e, f⟩ := Site.exists_glue₂ (Set.countable_range M.frame) c 1 g⁻¹ (Set.subset_compl_iff_disjoint_left.1 fun _ m => (l m).1)
    (Set.subset_compl_iff_disjoint_left.1 (by rintro _ ⟨_, m, rfl⟩; obtain ⟨_, n, rfl⟩ := (l m).2; simpa using n))
  have := s.copy (by simpa using h.1) (g := a) (Laurent.Frame.smul_eq_iff.2 fun n => e _ ⟨n, rfl⟩)
  rw [On.congr t f, perm_inv_perm] at this
  exact Classical.epsilon_spec (p := (M.IsSections · X)) ⟨_, this⟩

theorem comap (h : M.Good X) (f : Mat κ ι) : M.Good (X.comap f) :=
  let ⟨g, o, _⟩ := h.3
  ⟨Bdl.comap h.1, N.field.comap h.2, g, by rw [Hom.map_comap]; exact ⟨M.Off.comap o, fun k => ⟨_, ((h.copy g).sections o k).comap (h.copy g).1 o f⟩⟩⟩

theorem prod {Y : Λ.Sub κ} (h : M.Good X) (h' : M.Good Y) : M.Good (X.prod Y) := by
  obtain ⟨g, o⟩ := exists_on_compl (Set.countable_range M.frame) (X.prod Y)
  refine ⟨Class.prod _ h.1 h'.1, Class.prod _ h.2 h'.2, g, o, fun k => ?_⟩
  rw [Lax.map_prod] at o ⊢
  exact ⟨_, ((h.copy g).sections (by simpa using M.Off.map (f := .fst) o) k).prod ((h'.copy g).sections (by simpa using M.Off.map (f := .snd) o) k)
    (h.copy g).1 (h'.copy g).1⟩

theorem inf (h : M.Good X) (h' : M.Good Y) : M.Good (X ⊓ Y) := by rw [inf_eq_comap]; exact (h.prod h').comap _

theorem rk_Γ (h : M.Good X) (o : M.Off X) (k) : rk (M.Γ k X) = h0 ⊥ X k := let s := h.sections o k; (s.2.rk_le s.1 h.1 o).antisymm s.3
theorem le_Γ (h : M.Good X) (o : M.Off X) (n : Neutral S) : S ≤ M.Γ k X ↔ M.Values S X := (h.sections o k).le_iff h.1 o n

theorem Γ_eq (h : M.Good X) (o : M.Off X) (s : M.IsSections S X) : M.Γ k X = S :=
  (eq_of_le_of_rk_le ((h.le_Γ o s.1).2 s.2) ((h.rk_Γ o k).trans_le s.3)).symm

theorem Γ_inf (h : M.Good X) (h' : M.Good Y) (o : M.Off X) (o' : M.Off Y) (k) : M.Γ k (X ⊓ Y) = M.Γ k X ⊓ M.Γ k Y :=
  have s := (h.inf h').sections (M.Off.inf o o') k; have a := h.sections o k; have b := h'.sections o' k
  (le_inf ((h.le_Γ o s.1).2 (s.2.mono le_rfl inf_le_left)) ((h'.le_Γ o' s.1).2 (s.2.mono le_rfl inf_le_right))).antisymm
    (((h.inf h').le_Γ (M.Off.inf o o') (Neutral.inf a.1 b.1)).2 ((a.2.mono inf_le_left le_rfl).inf (b.2.mono inf_le_right le_rfl) o o'))

theorem Γ_comap (h : M.Good X) (o : M.Off X) (f : Mat κ ι) (k) : M.Γ k (X.comap f) = (M.Γ k X).comap (f.right _) :=
  (h.comap f).Γ_eq (M.Off.comap o) ((h.sections o k).comap h.1 o f)

theorem Γ_copy (h : M.Good X) (o : M.Off X) (e : g • M.frame = M.frame) (k) : M.Γ k (perm g X) = perm g (M.Γ k X) :=
  (h.copy g).Γ_eq (by simpa only [g.image_compl, Site.image_of_fix (Set.forall_mem_range.2 (Laurent.Frame.smul_eq_iff.1 e))] using On.image o g)
    ((h.sections o k).copy h.1 e)

theorem comap_widen (h : M.Good X) (o : M.Off X) (l : j ≤ k) : (M.Γ k X).comap ((Mat.widen l).left ι) = M.Γ j X :=
  have s := h.sections o
  ((h.le_Γ o (Neutral.comap (s k).1)).2 ((Values.widen_iff l o).1 ((s k).2.mono (map_le_iff.2 le_rfl) le_rfl))).antisymm
    (map_le_iff.1 ((h.le_Γ o (Neutral.map (s j).1)).2 ((Values.widen_iff l o).2 (s j).2)))

end Good

variable (M) in
theorem good_neutral (n : Neutral X) : M.Good X :=
  ⟨n.1, N.act.constants_le n, (exists_on_compl (Set.countable_range M.frame) X).imp fun _ o => ⟨o, fun _ => ⟨_, .of_neutral (by simpa)⟩⟩⟩

theorem Good.inter {X : κ → Λ.Sub ι} (h : ∀ a, M.Good (X a)) : M.Good (Lin.Sub.inter X) :=
  Finset.inf_induction (M.good_neutral Neutral.top) (fun _ a _ => a.inf) fun a _ => h a

theorem Γ_neutral (n : Neutral X) (o : M.Off X) (k) : M.Γ k X = X.right _ := (M.good_neutral n).Γ_eq o (.of_neutral n)

theorem Mild.isBundle_curve_kernel (m : M.Mild P) (k) : Bdl (M.curve.K k P) := by
  obtain ⟨f, e, -⟩ := GaussianFoundations.Rules.exists_frame M.curve k.succ_pos Set.countable_empty
  rw [← M.curve.comap_widen_K (by omega : k ≤ f.k)]
  exact Bdl.comap (isBundle_frame_kernel f m)

theorem Mild.sections (m : M.Mild P) (k w) :
    ∃ S, M.span.Rel (M.curve.σ.Γ k (sheaf (perm M.swap (M.curve.K w P)))) S ∧ M.IsSections S (perm M.swap (M.K w P)) :=
  (M.exists_D k w P).imp fun _ r => ⟨r, .of_rel (rel_perm _ (M.rel_K w P)) r (by simp) (by simpa using m.isBundle_curve_kernel w)
    (On.mono (On.image (On.mono (M.curve.on_K ..) M.sites) _) (M.swap_range.trans (Set.compl_subset_compl.2 M.sites)))⟩

theorem Mild.good (m : M.Mild P) (k) : M.Good (M.K k P) :=
  ⟨(isBundle_of_rel (M.rel_K k P)).2 (m.isBundle_curve_kernel k), M.field_K .., _, M.off_K .., fun j => (m.sections j k).imp fun _ => And.right⟩

theorem Mild.rel_D (m : M.Mild P) (k w) : M.span.Rel (M.curve.σ.Γ k (sheaf (perm M.swap (M.curve.K w P)))) (M.D k w P) := by
  obtain ⟨S, r, s⟩ := m.sections k w
  rwa [D, ((m.good w).copy _).Γ_eq (M.off_K ..) s]

variable (M) in
theorem good_code (z) : ∃ A, M.Good A ∧ M.R.ext A = M.curve.A z := by
  obtain ⟨A, a, e, r, s⟩ := M.code z
  obtain ⟨T, l, c, t⟩ := On.exists_countable (rel_on r (M.curve.off z))
  obtain ⟨g, f, d⟩ := GaussianFoundations.exists_copy M.curve.σ.countable c (Set.countable_range M.frame) (Set.subset_compl_iff_disjoint_left.1 l)
  have b := (isBundle_of_rel r).2 (M.curve.bdl z)
  refine ⟨A, ⟨b, a, g, On.compl (On.image t g) d, fun k => ?_⟩, e⟩
  obtain ⟨S, s⟩ := s k
  have h := IsSections.of_rel r s (by simp) (M.curve.bdl z) (M.curve.off z)
  exact ⟨perm g S, by simpa using h.1, h.2.of fun β => by rw [← (perm g).excess_hom_eq S]; simp [On.fixed (rel_on (M.rel_K k β) (M.curve.on_K ..)) f],
    by simpa using (h0_perm g (isSubbundlePair_bot b) k).trans_le h.3⟩

variable (M) in
def presented : Class (Sheaf.Core.lin Λ) where
  Mem F := M.Presented F
  top {ι} _ := ⟨ι, _, ⊤, 1, M.good_neutral Neutral.top, by simp⟩
  inf := by
    rintro _ _ _ _ ⟨_, _, X, f, x, rfl⟩ ⟨_, _, Y, h, y, rfl⟩
    refine ⟨_, _, X.prod Y ⊓ ker (f.comp .fst - h.comp .snd), f.comp .fst, (x.prod y).inf (M.good_neutral (by in_class)), ?_⟩
    rw [Sheaf.sheaf_inf (x.prod y).1 (by in_class), Sheaf.sheaf_prod x.1 y.1, Sheaf.sheaf_ker]
    ext; simp [Sum.exists_sum, sub_eq_zero]; grind
  map := by rintro _ _ _ _ h _ ⟨_, _, X, f, x, rfl⟩; exact ⟨_, _, X, _, x, (Lin.Sub.map_map ..).symm⟩
  comap := by
    rintro _ _ _ _ h _ ⟨_, _, X, f, x, rfl⟩
    refine ⟨_, _, Lin.Sub.prod ⊤ X ⊓ ker (h.comp .fst - f.comp .snd), .fst, ((M.good_neutral Neutral.top).prod x).inf (M.good_neutral (by in_class)), ?_⟩
    rw [Sheaf.sheaf_inf (Class.prod _ Bdl.top x.1) (by in_class), Sheaf.sheaf_prod Bdl.top x.1, Sheaf.sheaf_ker]
    ext; simp [Sum.exists_sum, sub_eq_zero]; grind

variable (M) in
def tame : Class Λ where
  Mem X := M.Tame X
  top := ⟨⊤, M.presented.top, by simp⟩
  inf := fun ⟨_, h, e⟩ ⟨_, k, f⟩ => ⟨_, M.presented.inf h k, by simp [e, f]⟩
  map {_ _ _ _ f _} := fun ⟨_, h, e⟩ => ⟨_, M.presented.map (f := f) h, by simp [e]⟩
  comap {_ _ _ _ f _} := fun ⟨_, h, e⟩ => ⟨_, M.presented.comap (f := f) h, by simp [e]⟩

theorem Good.presented (h : M.Good X) : M.presented (sheaf X) := ⟨ι, _, X, 1, h, by simp⟩
theorem Good.tame (h : M.Good X) : M.tame X := ⟨_, h.presented, Sheaf.sat_sheaf h.1⟩

theorem Presented.copy {F : Λ.Sheaf ι} (h : M.presented F) (g) : M.presented (Sheaf.move g F) :=
  let ⟨_, _, _, f, x, e⟩ := h; ⟨_, _, _, f, x.copy g, by simp [← e, Sheaf.move_sheaf]⟩

theorem Presented.exists_on {F : Λ.Sheaf ι} (h : M.presented F) {T : Set Site} (c : T.Countable) (l : Sheaf.Lies Tᶜ F) :
    ∃ (κ : Type) (_ : Finite κ) (X : Λ.Sub κ) (f : Mat κ ι), M.Good X ∧ On Tᶜ X ∧ (sheaf X).map f = F := by
  obtain ⟨_, _, X, f, x, rfl⟩ := h
  obtain ⟨S, s, o⟩ := GaussianFoundations.exists_on X
  obtain ⟨g, e, d⟩ := Sheaf.Lies.exists_move l c disjoint_compl_left s
  exact ⟨_, _, _, f, x.copy g, On.compl (On.image o g) d, by simpa [Sheaf.move_sheaf] using e⟩

theorem Tame.copy (h : M.tame X) (g) : M.tame (perm g X) := let ⟨_, p, e⟩ := h; ⟨_, Presented.copy p g, by simp [e]⟩
theorem Tame.isBundle_of_tame (h : M.tame X) : Bdl X := let ⟨_, _, e⟩ := h; e ▸ Sheaf.isBundle_sat _

theorem Tame.exists_on (h : M.tame X) {T : Set Site} (c : T.Countable) (l : On Tᶜ X) :
    ∃ (κ : Type) (_ : Finite κ) (Y : Λ.Sub κ) (f : Mat κ ι), M.Good Y ∧ On Tᶜ Y ∧ Y.map f = X := by
  obtain ⟨_, ⟨_, _, Y, f, y, rfl⟩, e⟩ := id h
  obtain ⟨S, s, o⟩ := GaussianFoundations.exists_on Y
  obtain ⟨g, x, d⟩ := exists_move_off (Tame.isBundle_of_tame h) l c s
  rw [Hom.map_map, Sheaf.sat_sheaf y.1] at e
  exact ⟨_, _, _, f, y.copy g, On.mono (On.image o g) d, by rw [← Hom.map_map, e, x]⟩

theorem Tame.field (h : M.tame X) : N.field X :=
  let ⟨_, _, _, _, y, _, e⟩ := Tame.exists_on h Set.countable_empty (by simp); e ▸ N.field.map y.2

variable (M) in
theorem closure_tame [Large Λ] (h : N.field X) : M.tame.closure X :=
  M.R.ext.mem_of_above M.R.keeps M.R.swaps <| M.curve.alg_le (M.R.ext.closed_above M.tame.closed_closure)
    (fun _ _ _ n => M.R.ext.neutral_le_above (fun _ _ _ n => M.tame.le_closure (M.good_neutral n).tame) (M.curve.C.neutral n))
    (fun g z => by
      obtain ⟨A, a, e⟩ := M.good_code z
      rw [← e, ← Ext.map_perm]; exact M.R.ext.above_self (M.tame.le_closure (a.copy g).tame)) (M.R.alg h)

end Model
end QuaternionForms.Global.Export
