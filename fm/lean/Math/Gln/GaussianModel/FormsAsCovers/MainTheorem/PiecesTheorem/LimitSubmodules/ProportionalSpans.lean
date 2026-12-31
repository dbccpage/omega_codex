import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.ApproximateSectionRanks

noncomputable section
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Yoneda (len mass len_comp mass_map mass_mono exists_finite)

variable {P α β γ σ : Type} [Divisors P] [Fintype α] [Fintype β] [Fintype σ] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {w : ℝ} (V : Wide Y H) {W : Wide Y H}
  [∀ a, IsLat Y.flat.C (V.obj a)] [∀ a, IsLat Y.flat.C (W.obj a)] (Q : ∀ a, Module.End Y.flat.Cᵐᵒᵖ (V.obj a)) (a : α → Deg H) (b : β → Deg H) (c : σ → Deg H) (x : β → α → Y.flat.Fn)

def IsNear : Prop := ∀ j i, x j i ∈ Y.wideSec ↑(b j - a i)

def solutionSpan (t : γ → σ → α → Y.flat.Fn) := ⨆ g, (nearSectionBlockMap V Q a b x).ker.map (nearSectionBlockMap V Q a c (t g))

open scoped Classical in
def stack (t : γ → σ → α → Y.flat.Fn) : σ ⊕ γ × β → γ × α → Y.flat.Fn := Sum.elim (fun k p => t p.1 k p.2) fun q p => if p.1 = q.1 then x q.2 p.2 else 0

theorem mass_solutionSpan [Fintype γ] (t : γ → σ → α → Y.flat.Fn) : mass (solutionSpan V Q a b c x t) =
    len (nearSectionBlockMap V Q (fun p : γ × α => a p.2) (Sum.elim c fun q : γ × β => b q.2) (stack x t)) - len (nearSectionBlockMap V Q (fun p : γ × α => a p.2) (Sum.elim c fun q : γ × β => b q.2) (stack x 0)) := by
  classical
  let Φ : (∀ p : γ × α, V.obj (a p.2)) →ₗ[Y.flat.Cᵐᵒᵖ] _ := ∑ g, nearSectionBlockMap V Q a c (t g) ∘ₗ .pi fun i => .proj (φ := fun p : γ × α => V.obj (a p.2)) (g, i)
  have val (v) : Φ v = ∑ g, nearSectionBlockMap V Q a c (t g) fun i => v (g, i) := LinearMap.sum_apply ..
  have mem (t : γ → σ → α → _) (v) : v ∈ (nearSectionBlockMap V Q (fun p : γ × α => a p.2) (Sum.elim c fun q : γ × β => b q.2) (stack x t)).ker ↔
      ∑ g, nearSectionBlockMap V Q a c (t g) (fun i => v (g, i)) = 0 ∧ ∀ g, nearSectionBlockMap V Q a b x (fun i => v (g, i)) = 0 := by
    simp only [LinearMap.mem_ker, funext_iff, Sum.forall, Prod.forall, Finset.sum_apply, nearSectionBlockMap_apply, Fintype.sum_prod_type, Pi.zero_apply]
    refine and_congr (forall_congr' fun _ => by rw [map_sum]; rfl) (forall₂_congr fun g j => ?_)
    rw [Fintype.sum_eq_single g fun _ n => Finset.sum_eq_zero fun _ _ => by simp [stack, n]; rfl]; simp only [stack, Sum.elim_inr, ite_true]; rfl
  generalize nearSectionBlockMap V Q (fun p : γ × α => a p.2) (Sum.elim c fun q : γ × β => b q.2) = B at mem
  have zero (g v) : nearSectionBlockMap V Q a c ((0 : γ → σ → α → _) g) v = 0 := funext (by simp [nearSectionBlockMap_apply])
  have e (t : γ → σ → α → _) : len (B (stack x t)) + mass (B (stack x t)).ker = _ := .trans (by rw [Submodule.map_top, top_inf_eq]; rfl) (mass_map (B (stack x t)) ⊤)
  have k := mass_map Φ (B (stack x 0)).ker
  rw [show _ ⊓ Φ.ker = (B (stack x t)).ker from SetLike.ext fun v => by rw [Submodule.mem_inf, mem, mem, LinearMap.mem_ker, val]; simp only [zero, Finset.sum_const_zero]; tauto,
    show Submodule.map Φ _ = solutionSpan V Q a b c x t from le_antisymm ?_ (iSup_le fun g => ?_)] at k
  · linarith only [k, e t, e 0]
  · rintro _ ⟨v, m, rfl⟩
    rw [val]; exact Submodule.sum_mem_iSup fun g => ⟨_, ((mem ..).1 m).2 g, rfl⟩
  rintro _ ⟨v, (m : _ = 0), rfl⟩
  have k (h) : (fun i => if h = g then v i else 0) = if h = g then v else 0 := by split <;> rfl
  exact ⟨fun p => if p.1 = g then v p.2 else 0, (mem ..).2 ⟨by simp only [zero, Finset.sum_const_zero], fun _ => by simp only [k]; split; exacts [m, map_zero _]⟩,
    by rw [val, Fintype.sum_eq_single g fun _ n => by simp only [n, ite_false]; exact map_zero _]; simp⟩

variable {V Q a b c x}

theorem solutionSpan_eq {R : ∀ a, Module.End Y.flat.Cᵐᵒᵖ (W.obj a)} (φ : Y.flat.Fn →+* Y.flat.Fn) (pos : 0 < w) (h : ∀ {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} {x},
    IsNear a b x → len (nearSectionBlockMap W R a b x) = w * len (nearSectionBlockMap V Q a b fun j i => φ (x j i))) (m : IsNear a b x) {t : γ → σ → α → Y.flat.Fn} (k : ∀ g, IsNear a c (t g)) :
    mass (solutionSpan W R a b c x t) = w * mass (solutionSpan V Q a b c (fun j i => φ (x j i)) fun g j i => φ (t g j i)) := by
  have one {γ : Type} [Fintype γ] (t : γ → σ → α → Y.flat.Fn) (k : ∀ g, IsNear a c (t g)) := h (a := fun p : γ × α => a p.2) (b := Sum.elim c fun q : γ × β => b q.2) (x := stack x t) <| by
    rintro (j | j) p; exacts [k .., by simp only [stack, Sum.elim_inr]; split; exacts [m .., zero_mem _]]
  have map {γ : Type} (t : γ → σ → α → Y.flat.Fn) : (fun j i => φ (stack x t j i)) = stack (fun j i => φ (x j i)) fun g j i => φ (t g j i) := by ext (j | j) p <;> simp [stack, apply_ite φ]
  have fin (F : Finset γ) : mass (solutionSpan W R a b c x fun g : F => t g) = w * mass (solutionSpan V Q a b c (fun j i => φ (x j i)) fun (g : F) j i => φ (t g j i)) := by
    rw [mass_solutionSpan, mass_solutionSpan, one (fun g : F => t g) (fun g => k g.1), one 0 fun _ _ _ => zero_mem _, map, map, mul_sub]; simp only [Pi.zero_apply, map_zero]; rfl
  refine le_antisymm (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)
  · obtain ⟨F, l⟩ := exists_finite _ l
    exact l.not_ge ((fin F).trans_le (mul_le_mul_of_nonneg_left (mass_mono (iSup_mono' fun g => ⟨g.1, le_rfl⟩)) pos.le))
  obtain ⟨F, l⟩ := exists_finite _ ((div_lt_iff₀' pos).2 l)
  exact ((div_lt_iff₀' pos).1 l).not_ge ((fin F).ge.trans (mass_mono (iSup_mono' fun g => ⟨g.1, le_rfl⟩)))

theorem const_wide (c : Y.flat.C) : emb _ Y.flat.Fn c ∈ Y.wideSec 0 := by
  obtain ⟨c, rfl⟩ := mk₃_surjective c
  choose x e using fun q => UltraPower.mk_surjective late (c q)
  convert (mem_wideSec .zero).2 ⟨_, rfl, nearby_sec (l := tripleUltrafilter.1) (.of_forall fun q => Y.const_mem_sec (x q))⟩ using 1
  simp only [fn_const, e]; exact emb_mk₃ c

theorem exists_mover (J : Site ↪ Site) (x : β → α → Y.flat.Fn) : ∃ θ : Y.flat.Fnˣ, θ.1 ∈ Y.wideSec 0 ∧ θ⁻¹.1 ∈ Y.wideSec 0 ∧ ∀ j i, QuaternionForms.move J (x j i) = θ * x j i * θ⁻¹.1 := by
  obtain ⟨S, c, o⟩ := exists_lies x
  obtain ⟨g, e⟩ := Site.exists_extend c J.injective.injOn
  obtain ⟨_, ⟨θ, rfl⟩, -, k⟩ := Yoneda.exists_swap Y.flat.C (J := .refl _) (g := g) (Set.disjoint_empty _) nofun (Set.countable_range fun p : β × α => x p.1 p.2)
  exact ⟨θ.map (emb _ Y.flat.Fn).toMonoidHom, const_wide _, const_wide _, fun j i => (move_eq _ ((o.apply j).apply i) e).trans ((Units.eq_mul_inv_iff_mul_eq _).2 (k _ ⟨(j, i), rfl⟩).symm)⟩

theorem exists_odd (x : β → α → Y.flat.Fn) : ∃ θ : Y.flat.Fnˣ, θ.1 ∈ Y.wideSec 0 ∧ θ⁻¹.1 ∈ Y.wideSec 0 ∧ ∀ j i, od (x j i) = θ * x j i * θ⁻¹.1 :=
  exists_mover TestsBoundedBy.odd x

theorem move_mem (J : Site ↪ Site) {s D} (m : s ∈ Y.wideSec D) : QuaternionForms.move J s ∈ Y.wideSec D :=
  let ⟨_, a, b, e⟩ := exists_mover (Y := Y) J fun _ _ : Unit => s; e () () ▸ wideSec_mono (by simp) (Y.wide.mul (Y.wide.mul a m) b)

theorem auxMap_mem {s D} (m : s ∈ Y.wideSec D) : od s ∈ Y.wideSec D := move_mem TestsBoundedBy.odd m

theorem len_move (J : Site ↪ Site) (m : IsNear a b x) : len (nearSectionBlockMap V (fun _ => .id) a b fun j i => QuaternionForms.move J (x j i)) = len (nearSectionBlockMap V (fun _ => .id) a b x) := by
  have le {x y s t} (m : IsNear a b x) (p : s ∈ Y.wideSec 0) (q : t ∈ Y.wideSec 0) (e : ∀ j i, (y : β → α → _) j i = s * x j i * t) :
      len (nearSectionBlockMap V (fun _ => .id) a b y) ≤ len (nearSectionBlockMap V (fun _ => .id) a b x) := by
    replace p (a : Deg H) : s ∈ Y.wideSec ↑(a - a) := by rwa [sub_self]
    replace q (a : Deg H) : t ∈ Y.wideSec ↑(a - a) := by rwa [sub_self]
    rw [show nearSectionBlockMap V _ a b y = (.piMap (fun j => nearSectionMul V (b j) (b j) s) ∘ₗ nearSectionBlockMap V (fun _ => .id) a b x) ∘ₗ .piMap fun i => nearSectionMul V (a i) (a i) t from LinearMap.ext fun v => funext fun j => by
      simp only [LinearMap.comp_apply, LinearMap.coe_piMap, Pi.map_apply, nearSectionBlockMap_apply, LinearMap.id_apply, map_sum, e, ← wideMul_wideMul_apply V (q _) (Y.wide.mul_mem_sub (m _ _) (p _)), ← wideMul_wideMul_apply V (m _ _) (p _)]]
    exact (len_comp ..).1.trans (len_comp ..).2.1
  obtain ⟨θ, p, q, e⟩ := exists_mover J x
  exact (le m p q e).antisymm (le (move_mem J <| m · ·) q p fun j i => by simp [e, mul_assoc])

theorem len_odd (m : IsNear a b x) : len (nearSectionBlockMap V (fun _ => .id) a b fun j i => od (x j i)) = len (nearSectionBlockMap V (fun _ => .id) a b x) := len_move TestsBoundedBy.odd m

end FormsAsCovers.Summit.Prime.Ends
