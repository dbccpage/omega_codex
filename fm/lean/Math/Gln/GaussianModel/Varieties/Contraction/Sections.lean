import Gln.GaussianModel.Varieties.Contraction.PlaceFamilies
import Gln.GaussianModel.Varieties.Contraction.Length
import Gln.GaussianModel.Varieties.Jets.Main
import Gln.GaussianModel.Varieties.MarkedSpace.Divisor

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Contract
open Module RamanujanBound Function TensorProduct Local Local.Value
open Jets (rlen Idx)
open Fintype (card)

variable {A Λ α β J : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] [Fintype α] [Fintype β] {S : Blocks}

class Central (z : G.O) : Prop where
  comm (x) : Commute z x
  spare : G.spare z = z
  shift (𝔣 : G.Frame) [G.Has 𝔣] : 𝔣.shift z = z

instance (v : Place A) : Central v.π := ⟨v.π_comm, v.spare_π, fun _ h => v.shift_π _ h.mem⟩
instance (z : G.O) [h : Central z] (k : ℕ) : Central (z ^ k) := ⟨fun x => (h.comm x).pow_left k, by simp [h.spare], fun _ _ => by simp [h.shift]⟩

theorem small_of_card {P : G.I → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] {𝔣 : G.Frame} {β : G.I → Idx} {s : ∀ i, Set (P i)} (v : ∀ i, β i → P i) {C : ℝ}
    (h : ∀ i, card (β i) ≤ C * card (𝔣.w i)) (le : ∀ i, s i ⊆ Submodule.span A (.range (v i))) : Small 𝔣 s := by
  have j i : β i ↪ Fin ⌈C⌉₊ × 𝔣.w i := (Embedding.nonempty_of_card_le (by simp; rify; grw [h, ← Nat.le_ceil])).some
  exact ⟨_, inferInstance, fun i => extend (j i) (v i) 0, fun i => (le i).trans (Submodule.span_mono (Set.range_subset_iff.2 fun k => ⟨_, (j i).injective.extend_apply ..⟩))⟩

def Based.of {T P : G.I → Type} [∀ i, Ring (T i)] [∀ i, Algebra A (T i)] [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, Module (T i) (P i)]
    {𝔣 : G.Frame} {𝒯 : Bounds A T} {E : ∀ i, Submodule A (P i)} {β : G.I → Idx} (b : ∀ i, Basis (β i) A (E i)) (π : ∀ i, P i →ₗ[A] E i) (h : ∀ i (p : E i), π i p = p)
    (s : ∀ K, 𝒯.Adm K → Small 𝔣 fun i => {p | ∃ t ∈ K i, ∃ k, t • (b i k).1 = p}) : Based 𝔣 𝒯 (fun i => (E i : Set (P i))) β :=
  ⟨(b · ·), fun i k => (b i).coord k ∘ₗ π i, fun i k => (b i k).2, by simp [h, Finsupp.single_apply, eq_comm],
    fun i p m => by simpa [h i ⟨p, m⟩, -Basis.sum_repr] using congrArg Subtype.val ((b i).sum_repr ⟨p, m⟩), s⟩

theorem defect_congr₂ [BigLength Λ] {M Γ Γ' σ : Type} [AddCommGroup M] [Module Λ M] [SeminormedAddCommGroup Γ] [SeminormedAddCommGroup Γ'] [LinearOrder σ]
    {N : Γ → Submodule Λ M} {N' : Γ' → Submodule Λ M} {x : σ → End Λ M} {d d' g g'} (h : ∀ n : ℕ, N (g + n • d) = N' (g' + n • d')) :
    koszulHomologyLength₄ N x (fun _ => d) g = koszulHomologyLength₄ N' x (fun _ => d') g' := by
  rw [koszulHomologyLength₄, show chains N (fun _ : σ => d) g = chains N' (fun _ : σ => d') g' by simp only [chains, Finset.sum_const, h], koszulHomologyLength₄]

theorem eq_defect [BigLength Λ] {M Γ σ : Type} [AddCommGroup M] [Module Λ M] [SeminormedAddCommGroup Γ] [LinearOrder σ]
    {N : Γ → Submodule Λ M} {N'} {x : σ → End Λ M} {d g g'} (h : ∀ n : ℕ, N (g + n • d) = N' (g' + n : ℤ)) : koszulHomologyLength₄ N x (fun _ => d) g = defect x N' g' := by
  rw [koszulHomologyLength₄, show chains N (fun _ : σ => d) g = .pi .univ fun T => N' (g' + T.card) by simp only [chains, Finset.sum_const, h], defect]

namespace Local
variable (c : G.coefs)

theorem coefs.spare (x) : Commute c.1 (G.spare x) := (c.2.1 _ ⟨x, rfl⟩).symm

theorem coefs.shift (𝔣 : G.Frame) [h : G.Has 𝔣] : 𝔣.shift c = c := Algebra.mem_iInf.1 (Algebra.mem_iInf.1 c.2.2 𝔣) h.mem

namespace Value
variable (Q Q' : G.Value Λ) {x : J → Submodule Λ Q} {W W' : Set (J × (α → G.Coef))} {N : Submodule Λ Q} {s : α → Q}

theorem form_apply (f : α → G.Coef) : Q.form f s = ∑ a, Q.op (f a).unop (s a) := by simp [form]

def forms (g : Matrix α β G.Coef) : (α → Q) →ₗ[Λ] β → Q := .pi fun b => Q.form (g · b)

theorem form_forms (g : Matrix α β G.Coef) (f) : Q.form f (Q.forms g s) = Q.form (g.mulVec f) s := by
  simpa [form_apply, forms, Matrix.mulVec, dotProduct] using Finset.sum_comm

variable {Q Q'}

theorem mem_sol : s ∈ Q.sol x W N ↔ (∀ a, s a ∈ N) ∧ ∀ c ∈ W, Q.form c.2 s ∈ x c.1 := by simp [sol]

theorem sol_map {x' N'} (f : Q →ₗ[Λ] Q') (c : ∀ c ∈ W, ∀ a q, f (Q.op (c.2 a).unop q) = Q'.op (c.2 a).unop (f q)) (hx : ∀ j, ∀ q ∈ x j, f q ∈ (x' j : Submodule Λ Q'))
    (h : ∀ a, f (s a) ∈ N') (m : s ∈ Q.sol x W N) : f ∘ s ∈ Q'.sol x' W N' :=
  mem_sol.2 ⟨h, fun w n => by simpa [form_apply, c w n] using hx _ _ ((mem_sol.1 m).2 w n)⟩

theorem sol_union : Q.sol x (W ∪ W') N = Q.sol x W N ⊓ Q.sol x W' N := by rw [sol, iInf_union, inf_inf_distrib_left]; rfl

theorem sol_anti (h : W ⊆ W') : Q.sol x W' N ≤ Q.sol x W N := inf_le_inf_left _ (biInf_mono h)

instance [BigLength Λ] [FinLen Λ N] : FinLen Λ (Q.sol x W N) := by unfold sol; infer_instance

variable {x : S.Mark → Submodule Λ Q} {W : Problem S G.Coef α} (g : Matrix α β G.Coef)

theorem sol_ker (h : x .zero = ⊥) : Q.sol x (W ∪ .ker g : Problem ..) N = Q.sol x W N ⊓ (Q.forms g).ker := by
  ext; simp +contextual [sol_union, mem_sol (W := Problem.ker g), Problem.ker, -Prod.forall, h, forms, funext_iff, mem_sol]

theorem sol_comap (h : Q.Whole N) (V : Problem S G.Coef β) : Q.sol x (W ∪ V.comap g) N = Q.sol x W N ⊓ (Q.sol x V N).comap (Q.forms g) := by
  ext s
  simp only [sol_union, Submodule.mem_inf, Submodule.mem_comap, mem_sol, Problem.comap, Set.forall_mem_image, form_forms]
  exact and_congr_right fun k => and_congr_left' (iff_of_true k.1 fun b => (Q.form_apply _).symm.subst (motive := (· ∈ N)) (sum_mem fun a _ => h _ _ (k.1 a)))

end Value

namespace Mod
variable {B : G.I → Type} [∀ i, Ring (B i)] [∀ i, Algebra A (B i)] {𝓑 : Bounds A B} (M : G.Mod Λ 𝓑) {H}

theorem act_coef {𝔣 : G.Frame} [G.Has 𝔣] {m : 𝔣.Mat B} (a : 𝓑.Adm H) (e : Entries H m) (q) : M.act (𝔣.ker m) (M.op c q) = M.op c (M.act (𝔣.ker m) q) :=
  coefs.shift c 𝔣 ▸ M.act_shift a e c q

theorem hom_forms (g : Matrix α β G.Coef) : (M.pi α).Hom (M.pi β) (M.forms g) :=
  ⟨fun x s => funext fun b => by simp [forms, form_apply, op_comm (coefs.spare ..)], fun a e s => funext fun b => by simp [forms, form_apply, M.act_coef _ a e]⟩

end Mod
end Local

namespace Layout
variable (L : Layout S G) (X : Variety A) [e : Embedded X S] {Q Q' : G.Value Λ} {N : Submodule Λ Q} {N' : Submodule Λ Q'}

theorem card_pos (i) : 0 < Fintype.card (L.frame.w i) := Nat.cast_pos.1 ((S.vol_pos fun k => Nat.cast_pos.2 (L.pos i k)).trans_eq (L.card i).symm)

def between (c d : ℚ) (i : G.I) : Submodule A X.A := X.deg (e.degree fun k => ⌈d * L.u i k⌉ - ⌈c * L.u i k⌉)

theorem ceil_le (c : ℚ) (u : ℕ) : ⌈c * u⌉ ≤ ⌈c⌉₊ * u := Int.ceil_le.2 (by push_cast; grw [← Nat.le_ceil])

theorem adm_between (c d) : (e.bounds L.u).Adm (L.between X c d) :=
  ⟨_, ⌈d - c⌉₊, fun i k => by grw [← ceil_le, sub_le_iff_le_add, ← Int.ceil_add_le]; simp [sub_mul], fun _ => le_rfl⟩

theorem between_add (c : ℚ) (n : ℤ) : L.between X c (c + n) = fun i => X.deg (n • e.unit (L.u i)) := funext fun i => by
  rw [between, Embedded.unit, ← map_zsmul]; congr; ext k
  rw [add_mul, show (n * L.u i k : ℚ) = (n * L.u i k : ℤ) by simp, Int.ceil_add_intCast]; simp

theorem degree_int (n : ℤ) (i) : (e.degree fun k => ⌈(n * L.u i k : ℚ)⌉) = n • e.unit (L.u i) := by
  rw [Embedded.unit, ← map_zsmul]; congr; ext k; exact_mod_cast Int.ceil_intCast (R := ℚ) (n * L.u i k)

omit L in
theorem exists_based [Jets.Base X] (c : ℚ) : ∃ C : ℝ, ∀ {G : Local A} (L : Layout S G), ∃ (β : G.I → Idx)
    (_ : Based L.frame (e.bounds L.u) (fun i => (X.deg (e.degree fun k => ⌈c * L.u i k⌉) : Set X.A)) β), ∀ i, Fintype.card (β i) ≤ C * Fintype.card (L.frame.w i) := by
  refine (Jets.exists_basis X ⌈c⌉₊).imp fun C h G L => ?_
  choose β b l using fun i => h _ (L.pos i) _ fun k => ceil_le c _
  refine ⟨β, .of b (fun i => (X.O.proj _).codRestrict _ (X.O.proj_mem _)) (fun i p => Subtype.ext (X.O.proj_of_mem p.2)) fun K ⟨g, D, le, k⟩ => ?_, by simpa [L.card]⟩
  obtain ⟨C, h⟩ := Jets.exists_basis X (D + ⌈c⌉₊)
  choose β' b' l using fun i => h _ (L.pos i) (g i + fun k => ⌈c * L.u i k⌉) fun k => by simpa [add_mul] using add_le_add (le i k) (ceil_le c _)
  refine small_of_card (fun i k => (b' i k).1) (C := C) (by simpa [L.card]) ?_
  rintro i _ ⟨t, m, j, rfl⟩
  exact (Submodule.mem_span_range_iff_exists_fun A).2 (((b' i).mem_submodule_iff'.1 (X.mul_mem (k i m) (b i j).2 (by simp))).imp fun _ => .symm)

variable {L X}

theorem sec_ker {𝔣 : G.Frame} (m : 𝔣.Mat _) : (L.sec X Q).act (𝔣.ker m) =
    (Q.toMod.tens (fun _ => X.A) L.frame (e.bounds L.u)).act (𝔣.ker fun i => (m i).map Algebra.TensorProduct.includeRight) := by simp only [Mod.map_ker]; rfl

theorem maps_sec {K N N'} (h : (Q.toMod.tens (fun _ => X.A) L.frame (e.bounds L.u)).Maps (fun i => tens₂ ⊤ (K i)) N N') : (L.sec X Q).Maps K N N' := fun 𝔣 _ m k => by
  simp only [Mod.map_ker]; exact h fun i p q => Submodule.apply_mem_map₂ (TensorProduct.mk ..) (Submodule.mem_top (x := 1)) (k i p q)

theorem _root_.GaussianVarieties.Contract.Local.Value.Stable.maps (h : Q.Stable N) : Q.toMod.Maps (fun _ => ⊤) N N := fun 𝔣 _ m _ _ => h.mat 𝔣 m

theorem maps_top (h : Q.Stable N) (c d) : (L.sec X Q).Maps (L.between X c d) (L.top X Q N c) (L.top X Q N d) := maps_sec fun _ _ _ k s m =>
  ⟨h.maps.sub trivial (L.adm_between X c d) k s m.1, Q.toMod.maps_part (H := fun _ => ⊤) trivial (L.adm_between X c d)
    (fun i _ a _ b => X.mul_mem a b (by rw [← map_add]; congr; ext; simp)) k s m.2⟩

theorem maps_mark (h : Q.Stable N) {K} (a : (e.bounds L.u).Adm K) (m) : (L.sec X Q).Maps K (L.mark X Q N m) (L.mark X Q N m) :=
  maps_sec <| h.maps.mark trivial a fun i t _ x n => by
    rw [show LinearMap.lTensor Qbar _ x = 1 ⊗ₜ t * x by clear n; induction x <;> simp [mul_add, *]]
    exact Ideal.mul_mem_left _ _ n

theorem mark_map {f} (h : Q.Hom Q' f) (k : ∀ q ∈ N, f q ∈ N') {m s} (n : s ∈ L.mark X Q N m) : Q.map _ _ _ Q' f s ∈ L.mark X Q' N' m :=
  mem_mark.2 fun r ω l z => by simpa [h.eval, h.scalar] using k _ (mem_mark.1 n r ω l z)

theorem top_map {f} (h : Q.Hom Q' f) {c s} (n : s ∈ L.top X Q N c) (k : ∀ l, f (Q.eval l s) ∈ N') : Q.map _ _ _ Q' f s ∈ L.top X Q' N' c :=
  ⟨mem_sub.2 fun l => h.eval l s ▸ k l, mem_part.2 fun l z => by rw [h.eval, mem_part.1 n.2 l z, map_zero]⟩

theorem whole_mark (h : Q.Whole N) (m) : (L.sec X Q).Whole (L.mark X Q N m) := fun x s n => mem_mark.2 fun r ω l z => by
  simpa [scalar, op_comm (Algebra.commute_algebraMap_left ..)] using h (L.frame.shift x) _ (mem_mark.1 n r ω l z)

theorem whole_top (h : Q.Whole N) (c) : (L.sec X Q).Whole (L.top X Q N c) := h.sub.inf whole_part

omit e in
theorem bar_zero (e : Embedded X S) {u} (h : ∀ k, 0 < u k) : (Blocks.Mark.zero.ideal u).map e.bar = ⊥ := by
  have : S.ideal Qbar ≤ RingHom.ker e.bar := Blocks.ideal_le_ker fun i f m => by
    simpa [Embedded.bar, MvPolynomial.comp_aeval_apply, Embedded.system] using
      congrArg (Algebra.TensorProduct.includeRight (R := A) (A := Qbar)).toRingHom.toIntAlgHom (e.aeval_system i f m)
  exact (Ideal.map_eq_bot_iff_le_ker _).2 fun f m => this (Ideal.Quotient.eq_zero_iff_mem.1 ((Ideal.map_eq_bot_iff_le_ker _).1 (Blocks.Mark.map_zero h) m))

theorem mark_zero (h : Q.Whole N) : L.mark X Q N .zero = Q.sub _ _ _ N := by
  have : ∀ i, ((Blocks.Mark.zero.turn L.conj).ideal (L.u i)).map e.bar = ⊥ := fun i => by
    rw [show Blocks.Mark.zero.turn L.conj = .zero from funext fun _ => by simp [Blocks.Mark.turn, Blocks.Mark.zero], bar_zero _ (L.pos i)]
  ext s
  simp only [mark, this, mem_mark, mem_sub]
  exact ⟨fun h l => by simpa using h 1 1 (fun _ => l) (by simp), fun k _ _ _ _ => sum_mem fun _ _ => h _ _ (k _)⟩

theorem mark_bot : L.mark X Q ⊥ .zero = ⊥ := (mark_zero whole_bot).trans (eq_bot_iff.2 fun _ m => Tens.ext (mem_sub.1 m))

variable [BigLength Λ] {z : G.O} [Central z]

theorem fine_top [Jets.Base X] (h : Q.Fine z N) (c) : (L.sec X Q).Fine z (L.top X Q N c) :=
  have ⟨_, k⟩ := exists_based X c
  have ⟨_, b, l⟩ := k L
  have ⟨_, _, _, k⟩ := b.exists_ratio L.card_pos l
  ⟨whole_top h.whole c, fun s m => Tens.ext fun l => by simpa [Central.shift] using h.kill _ (mem_sub.1 m.1 l), (k h).1⟩

variable (L X) in
structure Graded (z : G.O) (M : G.Mod Λ (e.bounds L.u)) (N : ℚ → Submodule Λ M) : Prop where
  stable (c) : M.Stable (N c)
  kill (c) : ∀ q ∈ N c, M.op z q = 0
  fin (c) : FinLen Λ (N c)
  maps (c d) : M.Maps (L.between X c d) (N c) (N d)

theorem graded_sol [Jets.Base X] (h : Q.Fine z N) {x : J → Submodule Λ Q} (w : ∀ j, Q.Whole (x j)) (m : J → S.Mark) (W : Set (J × (α → G.Coef))) :
    L.Graded X z ((L.sec X Q).pi α) fun c => (L.sec X Q).sol (fun j => L.mark X Q (x j) (m j)) W (L.top X Q N c) where
  stable c x _ n := sol_map ((L.sec X Q).op _) (fun _ _ _ => op_comm (coefs.spare ..).symm) (fun j => whole_mark (w j) _ _)
    (fun a => whole_top h.whole c _ _ ((mem_sol.1 n).1 a)) n
  kill c _ n := funext fun a => (fine_top h c).kill _ ((mem_sol.1 n).1 a)
  fin c := have := (fine_top (L := L) (X := X) h c).fin; inferInstance
  maps c d 𝔣 _ r k _ n := sol_map ((L.sec X Q).act (𝔣.ker r)) (fun _ _ _ => (L.sec X Q).act_coef _ (L.adm_between X c d) k)
    (fun j => maps_mark (w j).stable (L.adm_between X c d) _ k) (fun a => maps_top h.whole.stable c d k _ ((mem_sol.1 n).1 a)) n

namespace Graded
variable {M M' : G.Mod Λ (e.bounds L.u)} {N : ℚ → Submodule Λ M} {N' : ℚ → Submodule Λ M'} {f : M →ₗ[Λ] M'} {z : G.O}

theorem bot : L.Graded X z M ⊥ := ⟨fun _ => whole_bot.stable, by simp, fun _ => ⟨by simp⟩, by simp +contextual [Mod.Maps]⟩

theorem comap (h : L.Graded X z M N) (k : L.Graded X z M' N') (hom : M.Hom M' f) : L.Graded X z M fun c => N c ⊓ (N' c).comap f where
  stable c x q m := ⟨h.stable c x q m.1, by simpa [hom.op x] using k.stable c x _ m.2⟩
  kill c q m := h.kill c q m.1
  fin c := have := h.fin c; inferInstance
  maps c d _ _ _ n q m := ⟨h.maps c d n q m.1, by simpa [hom.act (L.adm_between X c d) n] using k.maps c d n _ m.2⟩

theorem ker (h : L.Graded X z M N) (hom : M.Hom M' f) : L.Graded X z M (N · ⊓ f.ker) := h.comap bot hom

theorem twist (h : L.Graded X z M N) (b : ℕ) : L.Graded X z M fun c => N (c + b) := ⟨fun _ => h.stable _, fun _ => h.kill _, fun _ => h.fin _, fun c d => by
  convert h.maps (c + b) (d + b) using 1
  unfold between; simp only [add_mul, ← Nat.cast_mul, Int.ceil_add_natCast, add_sub_add_right_eq_sub]⟩

theorem pow (h : L.Graded X z M N) (k : ℕ) : L.Graded X (z ^ (k + 1)) M N := { h with kill c q m := by simp [pow_succ, h.kill c q m] }

end Graded
end Layout
end GaussianVarieties.Contract
