import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.SubspaceCopies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.SubspaceDistance
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.LiftedModuleRows

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Products.Lat Products.Lat.Stage

variable {P ι κ β : Type} [Divisors P] [Fintype κ] [Fintype β] {d m C : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E E₁ E' : Stage F} {s : Point}
  {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} {n : ι} {a b a' b' e : Deg H} {K : Rounding F.first}

theorem corner_lim (c : Lat.Copy E E') (p : IsConvex a.1) (q : IsConvex b.1) (u v) : c.lim n b b .id (c.lim n a b u v) = c.lim n a b u v := congr($(c.comp p q u .id) v).symm

theorem app_copy (c : Lat.Copy E E') (u : Shifted (E.M n) e) (p : IsConvex a.1) (q : IsConvex b.1) (h : a + e = b) : (c.hom u).app a b = c.lim n a b (u.app a b) := by
  subst h; exact c.app u p q

theorem corner_part (c : Lat.Copy E E') {π : ∀ n, Shifted (E.M n) 0} (p : IsConvex a.1) {v} (h : v ∈ (part K (fun n => c.hom (π n)) n).1 a) (i) : c.lim n a a .id (v i) = v i := by
  obtain ⟨v, rfl⟩ := (summand_apply ..).le h
  change c.lim n a a .id ((c.hom (π n)).app a a (v i)) = (c.hom (π n)).app a a (v i)
  rw [app_copy c _ p p (add_zero a), corner_lim c p p]

theorem corner_subspaceCopy (c : Lat.Copy E E') (p : IsConvex a.1) {V v} (h : v ∈ copied (κ := κ) (a := a) (c.level n) V) (i) : c.lim n a a .id (v i) = v i :=
  congrFun ((iSup₂_le (by rintro u _ _ ⟨v, rfl⟩; exact funext fun _ => corner_lim c p p ..) : copied (c.level n) V ≤ LinearMap.eqLocus ((c.lim n a a .id).compLeft κ) .id) h) i

theorem lift_rows (p : IsConvex (a - m • F.deg s n).1) (k : Fin m) : IsConvex (a - F.deg (k.rev.1 • s) n).1 ∧
    a - F.deg (k.rev.1 • s) n + F.deg (m • s) n = a + (k.1 + 1) • F.deg s n ∧ IsConvex (a + (k.1 + 1) • F.deg s n).1 := by
  have e : m • F.deg s n = (k.rev.1 + (k.1 + 1)) • F.deg s n := congrArg (· • _) (by rw [Fin.val_rev]; omega)
  have up (j : ℕ) {b} (h : b = a - m • F.deg s n + j • F.deg s n) : IsConvex b.1 := h ▸ Divisors.add_mem p ((convex P).Convex.nsmul_mem (F.convex_deg s n) j)
  simp only [F.deg_nsmul]
  exact ⟨up (k + 1) (by rw [e]; module), by rw [e]; module, up (m + (k + 1)) (by module)⟩

namespace Lift

variable (L : Lift s m C ν E₁ E') (σ : Bool)

theorem exists_down (n) (a b : Deg H) : ∃ t : (E'.M n).obj b →ₗ[(E'.Y n).Cᵐᵒᵖ] (E'.M n).obj a, IsConvex a.1 → a + F.deg (m • s) n = b →
    ∀ v, t v ∈ (summand L.twin n).1 a ∧ (L.up n).app a b (t v) = L.copy.lim n b b .id v := by
  by_cases h : IsConvex a.1 ∧ a + F.deg (m • s) n = b
  · obtain ⟨t, l, e⟩ := exists_lift_map (f := (L.up n).app a b) (u := L.copy.lim n b b .id) (A := (summand L.twin n).1 a) (L.bij h.1 h.2).surjOn
    exact ⟨t, fun _ _ v => ⟨l ⟨v, rfl⟩, congr($e v)⟩⟩
  · exact ⟨0, fun p q => (h ⟨p, q⟩).elim⟩

@[irreducible] def down (n a b) := (L.exists_down n a b).choose

theorem down_spec (p : IsConvex a.1) (h : a + F.deg (m • s) n = b) (v) : L.down n a b v ∈ (summand L.twin n).1 a ∧ (L.up n).app a b (L.down n a b v) = L.copy.lim n b b .id v := by
  unfold down; exact (L.exists_down n a b).choose_spec p h v

theorem down_eq (p : IsConvex a.1) (h : a + F.deg (m • s) n = b) {v w} (i : w ∈ (summand L.twin n).1 a) (e : L.copy.lim n b b .id v = (L.up n).app a b w) : L.down n a b v = w :=
  (L.bij p h).injOn (L.down_spec p h v).1 i ((L.down_spec p h v).2.trans e)

theorem down_up (h : IsConvex a.1 ∧ a + F.deg (m • s) n = b ∧ IsConvex b.1) {w} (i : w ∈ (summand L.twin n).1 a) : L.down n a b ((L.up n).app a b w) = w :=
  L.down_eq h.1 h.2.1 i (let ⟨_, e⟩ := (L.bij h.1 h.2.1).mapsTo i; e ▸ corner_lim _ h.2.2 h.2.2 ..)

def drop (n) (k : Fin m) (a : Deg H) := (L.cover σ k.rev n).app (a - F.deg (k.rev.1 • s) n) a ∘ₗ L.down n _ (a + (k.1 + 1) • F.deg s n)

theorem drop_act (p : IsConvex (a - m • F.deg s n).1) (q : IsConvex (b - m • F.deg s n).1) (k x v) :
    L.drop σ n k b ((E'.M n).act _ _ x v) = (E'.M n).act a b x (L.drop σ n k a v) := by
  obtain ⟨p, e, p'⟩ := lift_rows p k; obtain ⟨q, f, q'⟩ := lift_rows q k
  refine .trans (congrArg ((L.cover σ k.rev n).app _ b) (L.down_eq q f (GradedSubmodules.act_mem _ (L.down_spec p e v).1 _ x) ?_)) ((L.cover σ k.rev n).comm (sub_add_cancel ..) (sub_add_cancel ..) x _)
  rw [(L.up n).comm e f, (L.down_spec p e v).2]; exact congr($((L.copy.level n).corner_comm p' q' x) v).symm

def raise (n) : Raise m C (E₁.M n) (E'.M n) (F.deg s n) (ν σ n) where
  copy := ⟨L.copy.lim n, L.copy.comp, fun u p q => ((L.copy.level n).rank u p q).trans (by rw [L.unit, div_self (E₁.pos n).ne']), L.copy.hom, L.copy.app⟩
  hom := L.hom σ
  hom_comp := L.hom_comp
  cover := L.drop σ n
  onto {a} p := by
    refine .trans (Fin.revPerm.iSup_congr fun k => ?_) (L.onto (by rwa [F.deg_nsmul]))
    have r := lift_rows p k
    rw [Fin.revPerm_apply, Shifted.map_apply _ (sub_add_cancel ..), drop, LinearMap.range_comp]
    exact congrArg _ (le_antisymm (fun _ i => ⟨_, L.down_up r i⟩) fun _ ⟨v, e⟩ => e ▸ (L.down_spec r.1 r.2.1 v).1)
  natural {k t a b} u p q h := LinearMap.ext fun v => by
    have key {a b a₁ b₁ a₂ b₂ : Deg H} (p : IsConvex a.1 ∧ a + F.deg (m • s) n = a₁ ∧ IsConvex a₁.1) (q : IsConvex b.1 ∧ b + F.deg (m • s) n = b₁ ∧ IsConvex b₁.1) (h : a + t = b)
        (x : a + F.deg (k.rev.1 • s) n = a₂) (y : b + F.deg (k.rev.1 • s) n = b₂) (v) :
        (L.cover σ k.rev n).app b b₂ (L.down n b b₁ (L.copy.lim n _ _ (u.app a₁ b₁) v)) = (L.hom σ u).app a₂ b₂ ((L.cover σ k.rev n).app a a₂ (L.down n a a₁ v)) := by
      obtain ⟨p, rfl, p'⟩ := p; obtain ⟨q, rfl, q'⟩ := q; subst x y
      refine L.natural u p q h _ (L.down_spec p rfl _).1 _ (L.down_spec q rfl _).1 ?_
      rw [(L.down_spec p rfl _).2, (L.down_spec q rfl _).2, corner_lim _ p' q', app_copy _ u p' q' (by rw [← h, add_right_comm])]
      exact congr($(L.copy.comp p' p' .id (u.app _ _)) v)
    exact key (lift_rows p k) (lift_rows q k) (by rw [← h, sub_add_eq_add_sub]) (sub_add_cancel ..) (sub_add_cancel ..) v
  ρ := L.ρ σ n
  isHeart := L.isHeart σ n
  rank := L.rank

theorem sub_apply (p : IsConvex (a - m • F.deg s n).1) {π : ∀ n, Shifted (E₁.M n) 0} {R : (K.on E').Sub} (l : R ≤ part K fun n => L.copy.hom (π n)) :
    (L.sub K σ R n).1 a = ⨆ k, Submodule.map ((L.drop σ n k a).compLeft (Fin (K.q n))) ((R n).1 _) := by
  rw [sub, sups_apply, sup_univ_eq_iSup]
  refine (Fin.revPerm.iSup_congr fun k => ?_).symm
  have r := lift_rows p k
  refine (Shifted.map_apply _ (sub_add_cancel a (F.deg (k.rev.1 • s) n)) _).trans (.trans (congrArg _ ?_) (Submodule.map_comp ((L.down n _ _).compLeft _) ..).symm)
  rw [back, part_eq]
  refine (congrArg (((summand L.twin).pow K.toMult n).1 _ ⊓ ·) (Shifted.comap_apply ((L.up n).pow _) r.2.1 (R n))).trans
    (le_antisymm (fun v i => ⟨_, i.2, funext fun j => L.down_up r (i.1 j trivial)⟩) ?_)
  rintro _ ⟨v, i, rfl⟩
  have e : ((L.up n).pow _).app _ _ ((L.down n (a - F.deg (k.rev.1 • s) n) _).compLeft (Fin (K.q n)) v) = v :=
    funext fun j => (L.down_spec r.1 r.2.1 _).2.trans (corner_part _ r.2.2 (l n _ i) j)
  exact ⟨fun j _ => (L.down_spec r.1 r.2.1 _).1, Submodule.mem_comap.2 (e.symm ▸ i)⟩

variable (c : Lat.Copy E E₁)

def rows (n) (V : ∀ a, Submodule (E.Y n).Cᵐᵒᵖ (κ → (E.M n).obj a)) (a : Deg H) :=
  ⨆ k, (copied ((c.trans L.copy).level n) (V _)).map ((L.drop σ n k a).compLeft κ)

theorem row_eq (p : IsConvex (a - m • F.deg s n).1) (Z : GradedSubmodules (power (E.M n) κ)) : (L.raise σ n).row (c.level n) Z a = L.rows σ c n Z.1 a :=
  iSup_congr fun k => congrArg _ (subspaceCopy_subspaceCopy _ (lift_rows p k).2.2 _ _ (fun _ => rfl) _)

theorem rows_iSup (p : IsConvex (a - m • F.deg s n).1) (V : β → ∀ a, Submodule (E.Y n).Cᵐᵒᵖ (κ → (E.M n).obj a)) : L.rows (κ := κ) σ c n (fun a => ⨆ i, V i a) a = ⨆ i, L.rows σ c n (V i) a :=
  (iSup_congr fun k => by rw [subspaceCopy_iSup _ (lift_rows p k).2.2, Submodule.map_iSup]).trans iSup_comm

theorem rows_sup (p : IsConvex (a - m • F.deg s n).1) (U V) : L.rows (κ := κ) σ c n (fun a => U a ⊔ V a) a = L.rows σ c n U a ⊔ L.rows σ c n V a :=
  (iSup_congr fun k => by rw [subspaceCopy_sup _ (lift_rows p k).2.2, Submodule.map_sup]).trans iSup_sup_eq

theorem rows_map (p : IsConvex (a - m • F.deg s n).1) (q : IsConvex (b - m • F.deg s n).1) (h : a + e = b) {y : β → κ → _} {y' : β → κ → _}
    (kept : ∀ j i ⦃a b : Deg H⦄, IsConvex a.1 → IsConvex b.1 → a + e = b → ((c.trans L.copy).level n).Takes a b ((E.M n).act a b (y j i)).hom ((E'.M n).act a b (y' j i)).hom)
    {U : ∀ a, Submodule _ (β → (E.M n).obj a)} {V : ∀ a, Submodule _ (κ → (E.M n).obj a)} (eq : ∀ ⦃a b⦄, a + e = b → U b = (V a).map (mat fun j i => ((E.M n).act a b (y j i)).hom)) :
    L.rows σ c n U b = (L.rows σ c n V a).map (mat fun j i => ((E'.M n).act a b (y' j i)).hom) := by
  rw [rows, rows, Submodule.map_iSup]
  refine iSup_congr fun k => ?_
  have x := (lift_rows p k).2.2; have z := (lift_rows q k).2.2
  have h' : a + (k.1 + 1) • F.deg s n + e = b + (k.1 + 1) • F.deg s n := by rw [← h, add_right_comm]
  rw [eq h', subspaceCopy_map _ x z, limAll_mat, ← Submodule.map_comp, ← Submodule.map_comp]
  refine SetLike.coe_injective (Set.EqOn.image_eq fun v m => funext fun j => ?_)
  simp only [LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp_apply, mat_apply, map_sum]
  exact sum_congr rfl fun i _ => .trans (congrArg _ (congr($((kept j i x z h').after x .id) (v i)).trans (congrArg ((E'.M n).act _ _ (y' j i)) (corner_subspaceCopy _ x m i)))) (L.drop_act σ p q k (y' j i) (v i))

end Lift

end FormsAsCovers.Summit.Products.First
