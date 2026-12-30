import Gln.GaussianModel.Ramanujan.Averaging.Poles.Defs
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ClosedSubscheme
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.DirectSums
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.DirectImage

namespace RamanujanBound.Average.Poles

open Variety Filter

variable {k K F V ι : Type} [Field k] [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module F V] {X W : Variety k} {ρ : X.A →+* F}
  {g h l : X.G} {a : X.A} {r s : F}

theorem exists_lift {M N : X.Mod} (e : N →ₛₗ[ρ] V) (inj : ∀ g, Set.InjOn e (N.deg g)) (u : M →ₛₗ[ρ] V) (d : X.G)
    (h : ∀ g, ∀ m ∈ M.deg g, ∃ x ∈ N.deg (g + d), e x = u m) : ∃ v ∈ M.homDeg N d, ∀ m, e (v m) = u m := by
  choose v mem eq using h
  let w := M.addOfParts fun g => .mk' (fun m : M.deg g => v g m m.2) fun m n => inj _ (mem ..) (add_mem (mem ..) (mem ..)) (by simp [eq])
  have hw {g m} (hm : m ∈ M.deg g) : w m = v g m hm := Mod.addOfParts_apply _ hm
  refine ⟨M.linearOf (.id _) w fun g h a ha m hm => ?_, fun g m hm => by simpa [hw hm] using mem g m hm,
    M.induction (fun g m hm => by simp [hw hm, eq]) (by simp +contextual)⟩
  rw [hw hm, hw (M.smul_mem ha hm)]
  exact inj _ (mem ..) (N.smul_mem' ha (mem ..) (add_assoc ..).symm) (by simp [eq])

theorem smul_H_of_sum {M N : X.Mod} {u : ι → N →ₗ[X.A] M} (v : ι → M →ₗ[X.A] N) (hu : ∀ i, u i ∈ N.homDeg M l)
    (sum : ∀ x, ∀ᶠ t : Finset ι in atTop, ∑ i ∈ t, v i (u i x) = a • x) {q : ℕ} (z : (M.H q).deg (g + l) = ⊥) {x} (hx : x ∈ (N.H q).deg g) :
    a • x = 0 := by
  obtain ⟨_, ⟨s, rfl⟩, y, e⟩ := exists_fg_H x
  obtain ⟨t, ht⟩ := (s.eventually_all.2 fun x _ => sum x).exists
  have c : (∑ i ∈ t, v i ∘ₗ u i) ∘ₗ (Submodule.span X.A (s : Set N)).subtype = LinearMap.lsmul X.A N a ∘ₗ Submodule.subtype _ :=
    LinearMap.ext fun x => LinearMap.eqOn_span (f := ∑ i ∈ t, v i ∘ₗ u i) (g := .lsmul X.A N a) (fun x m => by simpa using ht x m) x.2
  have o i : X.mapH q (u i) x = 0 := z.le (Mod.mapH_mem (hu i) hx)
  simpa [mapH_comp, e, o] using congr(X.mapH q $c y).symm

variable (K ρ) in
def values (g : X.G) : Submodule K F := .span K (ρ '' X.deg g)

theorem mem_values (ha : a ∈ X.deg g) : ρ a ∈ values K ρ g := Submodule.subset_span ⟨a, ha, rfl⟩

theorem values_mul : values K ρ g * values K ρ h ≤ values K ρ (g + h) := by
  rw [values, values, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  simpa using mem_values (K := K) (ρ := ρ) (X.mul_mem ha hb rfl)

theorem mul_mem_values (hr : r ∈ values K ρ g) (hs : s ∈ values K ρ h) (e : g + h = l) : r * s ∈ values K ρ l :=
  e ▸ values_mul (Submodule.mul_mem_mul hr hs)

variable [Algebra k K] [X.Projective] (com : ∀ c, ρ (algebraMap k _ c) = algebraMap K F (algebraMap k K c)) (hh : X.Polarises h)

include com hh in
theorem exists_values : ∃ (M : X.Mod) (e : M →ₛₗ[ρ] F), (∀ g, Set.BijOn e (M.deg g) (values K ρ g)) ∧
    ∀ᶠ n : ℕ in atTop, ∀ i, (M.H (i + 1)).deg (n • h) = ⊥ := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (X.extend K).A →ₐ[K] F, ∀ a, ψ ((X.extendMap K).ring a) = ρ a := by
    let _ := ((algebraMap K F).comp (algebraMap k K)).toAlgebra
    have : IsScalarTower k K F := .of_algebraMap_eq' rfl
    exact ⟨Algebra.TensorProduct.lift (Algebra.ofId K F) ⟨ρ, com⟩ fun _ _ => .all .., fun a => (by simp : algebraMap K F 1 * ρ a = _)⟩
  have im (g : X.G) : values K ρ g = ((X.extend K).deg g).map ψ.toLinearMap := by
    have : (X.extend K).deg g = .span K ((X.extendMap K).ring '' X.deg g) := (X.deg g).baseChange_eq_span K
    rw [this, Submodule.map_span, Set.image_image]
    exact congrArg (Submodule.span K) (Set.image_congr' hψ).symm
  let J := (X.extend K).core (RingHom.ker ψ)
  let M := (X.extend K).O.quot J
  let χ : (X.extend K).A ⧸ J →+* F := Ideal.Quotient.lift J ψ fun _ m => core_le m
  have b := (X.extendMap K).bijOn_fromPush M
  refine ⟨(X.extendMap K).push M, ⟨⟨χ ∘ (X.extendMap K).fromPush M, by simp⟩, fun a m => ?_⟩, fun g => Set.BijOn.comp (g := χ) (f := (X.extendMap K).fromPush M) ?_ (b g),
    ((hh.extend K).ample.eventually_H_eq_bot (M := M) .of_finite 0).mono fun n z i =>
      (Map.Same.H_eq_bot ⟨Map.tight_of_le _ Ideal.le_radical, _, b⟩).1 (zero_add (n • h) ▸ z i)⟩
  · obtain ⟨y, e⟩ := Ideal.Quotient.mk_surjective ((X.extendMap K).fromPush M m)
    simp only [Function.comp_apply, map_smulₛₗ, ← e, ← hψ]
    exact map_mul ψ _ _
  · rw [im]
    refine ⟨fun _ ⟨y, m, e⟩ => ⟨y, m, e ▸ rfl⟩, ?_, fun _ ⟨y, m, e⟩ => ⟨_, ⟨y, m, rfl⟩, e⟩⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ (e : ψ x = ψ y)
    exact (Submodule.Quotient.eq J).2 ((mem_core (sub_mem hx hy)).2 (by simp [e]))

variable (K V ρ) in
structure Embedding (f : Map W X) (N : W.Mod) where
  e : N →+ V
  smul (a : X.A) (x : N) : e (f.ring a • x) = ρ a • e x
  inj (g : W.G) : Set.InjOn e (N.deg g)
  const (c : K) {g : W.G} {x : N} : x ∈ N.deg g → ∃ y ∈ N.deg g, e y = algebraMap K F c • e x

variable {f : Map W X} {N : W.Mod}

omit [Algebra k K] [X.Projective] in
theorem Embedding.exists_smul (E : Embedding K V ρ f N) (hr : r ∈ values K ρ g) {b x} (hx : x ∈ N.deg b) :
    ∃ y ∈ N.deg (f.deg g + b), y ∈ N.spanDeg {b} ∧ E.e y = r • E.e x := by
  induction hr using Submodule.span_induction generalizing x with
  | mem _ m =>
    obtain ⟨a, ha, rfl⟩ := m
    exact ⟨_, N.smul_mem (f.map_mem ha) hx, Submodule.smul_mem _ _ (Mod.mem_spanDeg hx rfl), E.smul ..⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ u v =>
    obtain ⟨⟨y, a, b, c⟩, z, a', b', c'⟩ := And.intro (u hx) (v hx)
    exact ⟨_, add_mem a a', add_mem b b', by simp [c, c', add_smul]⟩
  | smul c r _ u =>
    obtain ⟨y, hy, e⟩ := E.const c hx
    simpa only [e, Algebra.smul_def, smul_smul, mul_comm] using u hy

variable (f N) in
def SameSpan : Prop := ∀ d g, ∀ x ∈ N.deg (f.deg g), x ∈ N.spanDeg {f.deg d} →
  ∀ S : AddSubmonoid N, (∀ a ∈ X.deg (g - d), ∀ y ∈ N.deg (f.deg d), f.ring a • y ∈ S) → x ∈ S

include com hh in
theorem exists_smallPoles (affine : X.irr.map f.ring ≤ W.irr.radical) {σ : X.A} {m : ℕ} (pos : 0 < m) (hσ : σ ∈ X.deg (m • h)) (ε : ℝ) (D C₀ : ℕ) :
    ∀ᶠ C : ℕ in atTop, ∀ {V ι : Type} [AddCommGroup V] [Module F V] {N : W.Mod} (E : Embedding K V ρ f N) (α : ι → V →ₗ[F] F) (w : ι → N),
      SameSpan f N → (∀ i, w i ∈ N.deg (D • f.deg h)) → (∀ x, ∀ᶠ t : Finset ι in atTop, ∑ i ∈ t, α i (E.e x) • E.e (w i) = E.e x) →
      (∀ b j : ℕ, ε * b + C₀ ≤ j * m → ∀ x ∈ N.deg (b • f.deg h), ∀ i, ρ σ ^ j * α i (E.e x) ∈ values K ρ ((b + j * m) • h - D • h)) →
      N.SmallPoles (f.deg h) (f.ring σ) m ε D C := by
  obtain ⟨M, ev, bij, z⟩ := exists_values com hh
  obtain ⟨n, z⟩ := eventually_atTop.1 z
  filter_upwards [eventually_ge_atTop C₀, eventually_ge_atTop (n + D), eventually_ge_atTop ⌈ε * D + C₀⌉₊] with C l₁ l₂ l₃ V ι _ _ N E α w same hw sum bound
  have lm := Nat.le_mul_of_pos_right C pos
  refine ⟨fun b j le x hx => ?_, fun q b x hx => ?_⟩
  · choose y d s e using fun i => E.exists_smul (bound b j (le_trans (by gcongr) le) x hx i) (hw i)
    obtain ⟨t, ht⟩ := (sum x).exists
    refine E.inj _ (sum_mem (t := t) fun i _ => d i) (N.smul_mem' (W.pow_mem (f.map_mem hσ) j) hx ?_) ?_ ▸ sum_mem fun i _ => s i
    · simp only [map_sub, map_nsmul]; module
    · simp only [map_sum, e, mul_smul, ← Finset.smul_sum, ht, ← map_pow, E.smul]
  let N₀ := N.sub (N.spanDeg {D • f.deg h})
  let e : f.push N₀ →ₛₗ[ρ] V := 
    ⟨⟨fun x => E.e (f.fromPush N₀ x).1, fun _ _ => by rw [map_add]; exact E.e.map_add ..⟩, 
      fun a x => (congrArg (E.e ·.1) ((f.fromPush N₀).map_smulₛₗ a x)).trans (E.smul ..)⟩
  have inj g : Set.InjOn e ((f.push N₀).deg g) := fun x hx y hy c =>
    f.push_eq hx hy (Subtype.ext (E.inj _ (f.fromPush_mem hx :) (f.fromPush_mem hy :) c))
  choose u hu eu using fun i => exists_lift ev (fun g => (bij g).injOn) (ρ σ ^ C • (α i).comp e) ((C * m) • h - D • h) fun g x hx =>
    (bij _).surjOn <| same (D • h) g (f.fromPush N₀ x).1 (f.fromPush_mem hx :) (by rw [map_nsmul]; exact (f.fromPush N₀ x).2)
      ((values K ρ _).toAddSubmonoid.comap ((ρ σ ^ C • α i).toAddMonoidHom.comp E.e)) fun a ha y hy => by
        have := mul_mem_values (l := g + ((C * m) • h - D • h)) (mem_values ha)
          (bound D C (mod_cast Nat.ceil_le.1 (l₃.trans lm)) y (map_nsmul f.deg D h ▸ hy) i) (by module)
        simpa [E.smul, mul_left_comm] using this
  choose v hv ev' using fun i => exists_lift e inj ((LinearMap.toSpanSingleton F V (E.e (w i))).comp ev) (D • h) fun g x hx =>
    let ⟨y, d, s, c⟩ := E.exists_smul ((bij g).1 hx) (hw i)
    ⟨f.toPush N₀ _ ⟨⟨y, s⟩, by rw [map_add, map_nsmul]; exact d⟩, f.toPush_mem .., (congrArg (E.e ·.1) (f.fromPush_toPush N₀ _)).trans c⟩
  obtain ⟨y, hy, rfl⟩ := (f.mapH_bijOn affine _ (f.bijOn_fromPush N₀) (q + 1) (b • h)).surjOn (map_nsmul f.deg b h ▸ hx)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show D ≤ b + C * m by omega)
  rw [← map_pow, ← map_smulₛₗ, smul_H_of_sum (a := σ ^ C) v hu (fun x => ?_) ?_ hy, map_zero]
  · rw [← add_sub_assoc, ← add_smul, hr, add_smul, add_sub_cancel_left]
    exact z r (by omega) q
  · induction x using Mod.induction with
    | add x y a b => exact (a.and b).mono fun t c => by simp [Finset.sum_add_distrib, c]
    | mem g x hx =>
      refine (sum (f.fromPush N₀ x).1).mono fun t ht => inj _ (sum_mem fun i _ => hv i _ _ (hu i g x hx))
        (Mod.smul_mem' _ (X.pow_mem hσ C) hx (by module)) ?_
      simp only [map_sum, ev', LinearMap.comp_apply, eu, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, smul_assoc, ← Finset.smul_sum]
      rw [map_smulₛₗ, map_pow]
      exact congrArg _ ht

end RamanujanBound.Average.Poles
