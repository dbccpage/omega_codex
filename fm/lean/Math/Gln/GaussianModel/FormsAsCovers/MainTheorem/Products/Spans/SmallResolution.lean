import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.RelationMatrices

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory GaussianFoundations.Laurent Grand Grand.GradedComplexes Grand.Limit RamanujanBound RamanujanBound.Axes RamanujanBound.Free Finset Products.Lat
open Summit.Model (block block_apply)
variable {r w : ℕ} {α : Type}

def SyzygyIndex (r : ℕ) (α : Type) : ℕ → Type | 0 => α | m + 1 => Fin (r + 1) × SyzygyIndex r α m
instance SyzygyIndex.finite [Fintype α] : ∀ m, Fintype (SyzygyIndex r α m) | 0 => ‹_› | m + 1 => letI := finite m; inferInstanceAs (Fintype (_ × _))
def total (k : Fin (r + 1) → Matrix α α (Pol r)) : Matrix α (Fin (r + 1) × α) (Pol r) := .of fun p q => k q.1 p q.2
def syz (w : ℕ) (k : Fin (r + 1) → Matrix α α (Pol r)) : ∀ m, Fin (r + 1) → Matrix (SyzygyIndex r α m) (SyzygyIndex r α m) (Pol r) | 0 => k | m + 1 => relation w fun _ => syz w k m

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S}
  [GradedRing 𝒜] [Ring R] {M : GrMod 𝒜 (ModuleCat.{0} R)} {Γ : AddSubmonoid G}

theorem Line.Full.mem_span {L : Line 𝒜 r} {θ} {z : Fin (r + 1) → _} (h : L.Full θ z) {D n : ℕ} (l : r + (r + 1) * D ≤ n) {x} (m : x ∈ L.part (n • θ)) :
    x ∈ Ideal.span (.range fun i => (z i).1 ^ D) := by
  let y : Coords L.grade (.multiples θ) r := ⟨θ, h.coords.x, AddSubmonoid.mem_multiples _, h.coords.mem⟩
  have : y.From (selfMod L.grade) 0 := fun b m => Whole.exact_of_noZero (Δ := AddSubmonoid.multiples θ) y.mem (h.noZero (L.full h.pos)) (fun _ m n => ⟨y.up m n rfl, y.up m n rfl⟩)
    (fun _ ⟨n, e⟩ => by simpa [← e, Full.axes] using Tests.regular_of_koszul (𝔸 := (L.full h.pos).axes) (L.exact_cen h.pos) n (by simp)) (by simpa using m)
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le l
  refine Set.mem_of_eq_of_mem (Rees.val_of (F := L.part) _ x m).symm (this.onto (D := D) (c := n • θ) (y.up (zero_mem _) k (by simp only [e, y]; module))
    ((Ideal.span (.range fun i => (z i).1 ^ D)).toAddSubgroup.comap ((Rees.val L.part).toAddMonoidHom.comp (L.grade (n • θ)).subtype)).toIntSubmodule (fun i b e v => ?_) ⟨_, Rees.of_mem _ x m⟩)
  change Rees.val L.part ((selfMod L.grade).act b _ _ v).1 ∈ Ideal.span _
  rw [selfMod_act (by rw [← e, add_sub_cancel_left]; exact y.pow_mem i D), map_mul, map_pow, show Rees.val _ (y.x i).1 = _ from L.val_cen (h.mem i), ← Subring.mem_center_iff.1 (_root_.pow_mem (z i).2 D)]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
end

namespace Coords
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] {M : GrMod 𝒜 (ModuleCat.{0} R)}
  {Γ : AddSubmonoid G} (z : Coords 𝒜 Γ r) [Fintype α] {k : Fin (r + 1) → Matrix α α (Pol r)} {a b c : G}

theorem total_apply (v) : (z.mat M (total k) 0).app a b v = ∑ i, (z.mat M (k i) 0).app a b (v ⟨i, ·⟩) := funext fun _ => by
  rw [Finset.sum_apply]; simp [mat_apply, total, Fintype.sum_prod_type]
theorem total_single (j) (v : α → M.obj a) : (z.mat M (total k) 0).app a b (fun p => if p.1 = j then v p.2 else 0) = (z.mat M (k j) 0).app a b v := by
  rw [total_apply, Fintype.sum_eq_single j fun i ne => by simp only [ne, ite_false]; exact map_zero _]; simp
theorem range_total : ((z.mat M (total k) 0).app a b).range = ⨆ i, ((z.mat M (k i) 0).app a b).range :=
  le_antisymm (fun _ ⟨v, e⟩ => e ▸ z.total_apply v ▸ sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rfl⟩) (iSup_le fun j _ ⟨v, e⟩ => ⟨_, (z.total_single j v).trans e⟩)

theorem next_apply (j v) : (z.mat M (relation w (fun _ => k) j) 0).app a b v =
    (power M _).act a b ((z.x j).1 ^ (2 * w)) v - fun p => if p.1 = j then (z.mat M (total k) 0).app a b v p.2 else 0 := by
  classical
  refine eq_sub_of_add_eq (.trans (congrArg _ (funext fun p => ?_)) ((z.mat_add ..).symm.trans
    ((congrArg (fun x => (z.mat M x _).app a b v) (sub_add_cancel ..)).trans (z.mat_scalar j v))))
  split <;> simp [*, mat_apply, eval, total]

structure Stable (M : GrMod 𝒜 (ModuleCat.{0} R)) (w : ℕ) (k : Fin (r + 1) → Matrix α α (Pol r)) : Prop where
  forms (i : Fin (r + 1)) : Forms (2 * w) (k i)
  eq {a b : G} (i j : Fin (r + 1)) (v : α → M.obj a) : a + (2 * w) • z.h = b →
    (z.mat M (k j) 0).app b (b + (2 * w) • z.h) ((z.mat M (k i) 0).app a b v) = (power M α).act _ _ ((z.x j).1 ^ (2 * w)) ((z.mat M (k i) 0).app a b v)

variable {z}

theorem Stable.zero (h : z.Stable M w k) (p : a + (2 * w) • z.h = b) (q : b + (2 * w) • z.h = c) (v) :
    (z.mat M (total k) 0).app b c ((z.mat M (total (relation w fun _ => k)) 0).app a b v) = 0 := by
  rw [z.total_apply v, map_sum]; refine sum_eq_zero fun j _ => ?_
  rw [next_apply, map_sub, total_single, sub_eq_zero]; subst q
  exact ((z.mat M (total k) _).comm p rfl _ _).trans (by erw [z.total_apply, map_sum, map_sum]; exact sum_congr rfl fun i _ => (h.eq i j _ p).symm)

theorem Stable.syz (h : z.Stable M w k) : ∀ m, z.Stable M w (Spans.syz w k m)
  | 0 => h
  | m + 1 => ⟨relation_forms fun _ => (h.syz m).forms, fun i j v e => (z.next_apply j _).trans (sub_eq_self.2 (funext fun _ => by
    erw [← z.total_single (k := relation w fun _ => Spans.syz w k m) i v, (h.syz m).zero e rfl]; exact ite_self _))⟩

theorem _root_.FormsAsCovers.Summit.Products.Spans.Local.stable {F} {x : _ → _ → Matrix α α _} (L : Local (R := R) z F w x) (h : ∀ i j, Forms (2 * w) (x i j)) : z.Stable M w (relation w x) :=
  ⟨relation_forms h, fun {a b} i j v e => (L.relation_apply rfl (by module) _).trans (sub_eq_self.2 (funext fun _ => by
    have q : a + w • z.h + w • z.h = b := by rw [← e]; module
    erw [L.relation_apply rfl q, map_sub, L.cover_single, L.into_out q rfl, (L.cover M).comm rfl rfl, sub_self, map_zero]; exact ite_self _))⟩

theorem kills {x} (m : x ∈ Ideal.span (.range fun i => (z.x i).1 ^ (2 * w))) (p : a + (2 * w) • z.h = b) {v} (h : (z.mat M (total k) 0).app a b v = 0) {c'} (q : c + (2 * w) • z.h = c') :
    (power M _).act a c' x v ∈ ((z.mat M (total (relation w fun _ => k)) 0).app c c').range := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  refine ((z.mat M (total (relation w fun _ => k)) _).range_apply q).le (Set.mem_of_eq_of_mem (congr($((map_sum ((power M _).act a c') ..)) v).trans
    (congr($(ModuleCat.hom_sum ..) v).trans (LinearMap.sum_apply ..))) (Submodule.sum_mem _ fun j _ => ?_))
  refine Set.mem_of_eq_of_mem (act_act (M := power M _) (z.pow_mem j _) p (y j) v).symm (GradedSubmodules.act_mem _ ?_ _ _)
  rw [Slide.range_apply _ p]
  exact ⟨_, (z.total_single j v).trans ((z.next_apply j v).trans (sub_eq_self.2 (funext fun _ => by rw [h]; exact ite_self _)))⟩

end Coords

namespace Lens.Setup
variable {G B F κ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] {𝒜 : G → AddSubgroup B} [GradedRing 𝒜] [OpField F] {d : ℕ} {K : ℝ} {c : ℚ≥0} {L : Lens d w K c} {l : Line 𝒜 d}
  {Γ : AddSubmonoid G} {x : Fin (d + 1) → κ → κ → B} (s : L.Setup l Γ x) (M : GrMod 𝒜 (ModuleCat.{0} Fᵐᵒᵖ)) {e : G}

abbrev Term (m : ℕ) := SyzygyIndex d (Fin (d + 1) × L.μ) m × Box d s.r s.N

def diff (e : G) (m : ℕ) : power M (s.Term (m + 1)) ⟶ (power M (s.Term m)).twist e :=
  ⟨fun a => ModuleCat.ofHom ((LinearEquiv.curry Fᵐᵒᵖ (M.obj (a + e)) _ _).symm.1 ∘ₗ (s.z.mat (s.J.mod M) (total (syz (w * L.q) (relation (w * L.q) L.mat) m)) 0).app a (a + e) ∘ₗ
    (LinearEquiv.curry Fᵐᵒᵖ (M.obj a) _ _).1), fun a b y => ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun p => by
      have := congr($((s.z.mat (s.J.mod M) (total (syz (w * L.q) (relation (w * L.q) L.mat) m)) e).comm (a := a) (b := b) rfl rfl (1 ⊗ₜ y) (Function.curry v)) p.1 p.2)
      erw [show (power (s.J.mod M) _).act a b (1 ⊗ₜ y) (Function.curry v) = Function.curry (M.act a b y <| v ·) from
        funext₂ fun i β => s.J.act_tmul (M := M) (a := a) (b := b) y (Function.curry v i) β] at this
      exact this.trans (s.J.act_tmul (M := M) (a := a + e) (b := b + e) y _ p.2)⟩

theorem card_term [Fintype κ] (m) : Fintype.card (s.Term m) = (d + 1) ^ m * Fintype.card κ := by
    rw [← Fintype.card_congr s.i, Fintype.card_prod, Fintype.card_prod (_ × _), ← mul_assoc]; congr 1
    exact m.rec (one_mul _).symm fun m ih => (Fintype.card_prod (Fin (d + 1)) (SyzygyIndex d _ m)).trans (by rw [ih, Fintype.card_fin, pow_succ', mul_assoc])

theorem diff_diff (he : l.deg (2 * w) = e) (m a v) : (s.diff M e m).app (a + e) ((s.diff M e (m + 1)).app a v) = 0 := by
    obtain ⟨_, _, ⟨loc⟩, -⟩ := L.main ⟨s.z, Fᵐᵒᵖ⟩
    have h (a) : a + (2 * (w * L.q)) • s.z.h = a + e := congrArg _ ((L.deg_eq l 2).trans he)
    exact congrArg Function.uncurry (((loc.stable (M := s.J.mod M) L.forms).syz m).zero (h a) (h _) (Function.curry v))

theorem kills (he : l.deg (2 * w) = e) {m a b v} (y : B) (p : a + l.deg (9 * (d + 1) * w) = b + e) (o : (s.diff M e m).app a v = 0) :
  ∃ u, (s.diff M e (m + 1)).app b u = (power M _).act a (b + e) y v := by
    have h (a) : a + (2 * (w * L.q)) • s.z.h = a + e := congrArg _ ((L.deg_eq l 2).trans he)
    obtain ⟨u, k⟩ := Coords.kills (z := s.z) (M := s.J.mod M) (k := syz (w * L.q) (relation (w * L.q) L.mat) m) (v := Function.curry v)
      (s.full.mem_span (n := 9 * (d + 1) * (w * L.q)) (by nlinarith [mul_pos L.w0 L.q0]) (s.J.tmul_mem 1 (x := (DirectSum.decompose 𝒜 y (b + e - a)).1)
        (by convert (DirectSum.decompose 𝒜 y (b + e - a)).2 using 2; simp [← p, -nsmul_eq_mul, L.deg_eq]))) (h a) (congrArg Function.curry o) (h b)
    exact ⟨Function.uncurry u, funext fun i => congr($k i.1 i.2).trans ((s.J.act_tmul ..).trans congr($(M.act_decompose a (b + e) y) _))⟩

def jets : power M κ ⟶ power M (s.Term 0) := ⟨fun a => ModuleCat.ofHom ((LinearEquiv.curry Fᵐᵒᵖ (M.obj a) _ _).symm.1 ∘ₗ s.into M a), fun _ _ y =>
  ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun p => s.J.taylor_act s.T y (v <| s.i ⟨p.1, ·⟩) p.2⟩

theorem jets_mem (A : GradedSubmodules M) {a} {v : κ → M.obj a} (h : ∀ i, v i ∈ A.1 a) (p) : (s.jets M).app a v p ∈ A.1 a := by
  change s.J.taylor M s.T a (v <| s.i ⟨p.1, ·⟩) p.2 ∈ _
  rw [Jets.taylor, block_apply]; exact sum_mem fun _ _ => GradedSubmodules.act_mem A (h _) _ _

theorem into_mem (A : GradedSubmodules M) {a v} {u : s.Term 1 → M.obj a} (m : ∀ p, u p ∈ A.1 a) (h : (s.diff M e 0).app a u = (s.jets M).app (a + e) v) :
    s.into M _ v ∈ ⨆ j, Submodule.map ((s.z.mat (s.J.mod M) (relation (w * L.q) L.mat j) 0).app a (a + e)) (.pi .univ fun _ => .pi .univ fun _ => A.1 a) := by
  rw [show s.into M _ v = (s.z.mat (s.J.mod M) (total (relation (w * L.q) L.mat)) 0).app a (a + e) (Function.curry u) from (congrArg Function.curry h).symm, s.z.total_apply]
  exact sum_mem fun j _ => Submodule.mem_iSup_of_mem j ⟨_, fun i _ β _ => m ((j, i), β), rfl⟩

theorem comap_jets (a) : Submodule.comap ((s.jets M).app (a + e)).hom ((s.diff M e 0).app a).hom.range = .comap (s.into M _) ((s.z.base (s.J.mod M) (relation (w * L.q) L.mat) e).1 _) := by
  rw [s.z.base_apply rfl]; erw [← s.z.range_total]
  exact Submodule.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨Function.curry v, congrArg Function.curry h⟩, fun ⟨v, h⟩ => ⟨Function.uncurry v, congrArg Function.uncurry h⟩⟩

theorem le_tor [Fintype κ] (he : l.deg (2 * w) = e) [∀ a, Module.Finite Fᵐᵒᵖ (M.obj a)] (A : GradedSubmodules M) (a) :
    xs (.pi .univ (fun _ => A.1 _) ⊓ ⨆ j, (block M (fun _ => a + e) (fun _ => a + e + e) (x j)).range) (⨆ j, .map (block M (fun _ => a + e) (fun _ => a + e + e) (x j)) (.pi .univ fun _ => A.1 _)) ≤
      xs ((s.diff (GradedSubmodules.quot A) e 0).app (a + e)).hom.ker ((s.diff (GradedSubmodules.quot A) e 1).app a).hom.range + (d + 1) * L.ε * xs (⊤ : Submodule Fᵐᵒᵖ (κ → M.obj (a + e))) ⊥ := by
  refine (relLength_triangle₂ _ _ _).trans (add_le_add ?_ (s.near A))
  have nat (m a v) : (s.diff (GradedSubmodules.quot A) e m).app a ((A.1 a).mkQ.compLeft _ v) = (A.1 _).mkQ.compLeft _ ((s.diff M e m).app a v) := funext fun p => by
    simp [diff, Function.uncurry, Coords.mat_apply, -Submodule.mkQ_apply]; rfl
  refine le_trans (relLength_mono₂ ?_ ?_) ((relLength_comap_le₂ ((s.jets M).app (a + e + e)).hom ..).trans ((relLength_map_le₂ ((s.diff M e 0).app (a + e)).hom ..).trans (relLength_comap_le₂ ((A.1 (a + e)).mkQ.compLeft _) ..)))
  · rintro v ⟨m, h⟩
    obtain ⟨u, k⟩ := (s.comap_jets M (a + e)).ge ((s.z.base_apply (M := s.J.mod M) (k := relation (w * L.q) L.mat) (a := a + e) (e := e) rfl).ge (s.le h))
    exact ⟨u, (nat 0 _ u).trans (funext fun p => (Submodule.Quotient.mk_eq_zero _).2 (by rw [k]; exact s.jets_mem M A (m · trivial) p)), k⟩
  rintro v ⟨u, ⟨t, h⟩, k⟩
  obtain ⟨t, rfl⟩ := (A.1 a).mkQ_surjective.comp_left t
  replace k : (s.diff M e 0).app _ (u - (s.diff M e 1).app a t) = (s.jets M).app _ v := (map_sub ..).trans ((sub_eq_self.2 (s.diff_diff M he 0 a t)).trans k)
  exact s.into_mem M A (fun p => (Submodule.Quotient.eq _).1 (congrFun (h.symm.trans (nat 1 a t)) p)) k

end Lens.Setup
end FormsAsCovers.Summit.Products.Spans
