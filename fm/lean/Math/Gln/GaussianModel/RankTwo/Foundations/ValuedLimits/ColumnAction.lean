import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Module

noncomputable section
namespace RankTwoForms.Prevaluation
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Topology Maass.Reduction.ValuationRanks.Valuations
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap ker map_mono comap_mono
open Maass.Adic (Scalars)
open Lin.Map (ofMat)

variable {L : Lin} [Tensor L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {s t : ℝ} {a : L.Map μ ι} {R : L.Sub (κ ⊕ ι)}

@[simp] theorem onMap_perm_mul (g h) : (perm g).onMap ((perm h).onMap a) = (perm (g * h)).onMap a :=
  Lin.Map.graph_injective (by simp only [← Hom.map_graph, perm_mul])

@[simp] theorem onMap_perm_one : (perm 1).onMap a = a := Lin.Map.graph_injective (by simp only [← Hom.map_graph, perm_one])

theorem forall_mem_iff {X : L.Sub ι} : (∀ w, a w ∈ X) ↔ a.range ≤ X := by simp [SetLike.le_def]

theorem forall_mem_perm (g) {X : L.Sub ι} : (∀ w, (perm g).onMap a w ∈ perm g X) ↔ ∀ w, a w ∈ X := by
  rw [forall_mem_iff, forall_mem_iff, ← (perm g).le_iff (Y := X)]; simp

theorem onMap_perm_surjective (g) : Function.Surjective ((perm g).onMap : L.Map μ ι → _) := fun a => ⟨(perm g⁻¹).onMap a, by simp⟩

variable [Complete L] (ϖ : Prevaluation L) {Y Z : ϖ.Mod ι}

def transport (F : ∀ {ι : Type} [Finite ι], ϖ.Mod ι → ϖ.Mod ι) (ψ : ∀ {ι : Type} [Finite ι], L.Map Unit ι → L.Map Unit ι)
    (b : ∀ {ι : Type} [Finite ι], Function.Bijective (ψ (ι := ι)))
    (c : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (a), (ofMat f).comp (ψ a) = ψ ((ofMat f).comp a))
    (h : ∀ {ι : Type} [Finite ι] (Y : ϖ.Mod ι) (a), Has (F Y) (ψ a) ↔ Has Y a) : Hom ϖ.lin ϖ.lin :=
  .mk' F (fun _ _ => has_ext (b.2.forall.2 fun _ => by simp only [has_inf, h]))
    (fun _ _ => has_ext (b.2.forall.2 fun _ => by rw [h, has_map, has_map, Iff.comm, b.2.exists]; simp only [h, c, b.1.eq_iff]))
    fun _ _ => has_ext (b.2.forall.2 fun _ => by simp only [has_comap, h, c])

@[irreducible] def twist (t : ℝ) : Hom ϖ.lin ϖ.lin := ϖ.transport (fun Y => (ϖ.act (ϖ t • 1)).image Y) (ϖ t • ·)
  (MulAction.bijective₀ (ϖ.ne_zero t)) (by simp) (by simp [smul_right_inj])

theorem exists_move (g) (Y : ϖ.Mod ι) : ∃ Z : ϖ.Mod ι, ∀ {μ : Type} [Finite μ] (a : L.Map μ ι), Has Z ((perm g).onMap a) ↔ Has Y a := by
  obtain ⟨_, _, R, rfl⟩ := exists_via Y
  refine ⟨ϖ.via (perm g R), fun a => ?_⟩
  rw [has_via, has_via, Via, (onMap_perm_surjective g).exists]
  exact exists_congr fun u => (ϖ.integral_perm g).and (by simpa [Lin.Sub.Rel] using forall_mem_perm (a := u.pair a) g (X := R))

@[irreducible] def move (g : Equiv.Perm Site) : Hom ϖ.lin ϖ.lin := ϖ.transport (fun Y => (ϖ.exists_move g Y).choose) (perm g).onMap
  ⟨(perm g).onMap_injective, onMap_perm_surjective g⟩ (by simp) fun Y => (ϖ.exists_move g Y).choose_spec

theorem has_proj : Has (ϖ.via R) ((ofMat .snd).comp (ϖ.proj R)) :=
  has_via.2 ⟨_, (Integral.ofMat .fst).comp (ϖ.isProj R).pol, fun w => by simpa using mem_iff_rel.1 ((ϖ.isProj R).mem w)⟩

theorem via_le_sub {X} : ϖ.via R ≤ ϖ.sub X ↔ R.map .snd ≤ X :=
  ⟨fun h => by simpa [(ϖ.isProj R).range] using forall_mem_iff.1 (has_sub.1 (ϖ.has_proj.mono h)),
    fun h => le_of_has fun _ m => has_sub.2 fun w => h (mem_map_snd.2 ⟨_, (has_via.1 m).choose_spec.2 w⟩)⟩

theorem exists_span : ∃ φ : Hom ϖ.lin L, ∀ {ι κ : Type} [Finite ι] [Finite κ] (R : L.Sub (κ ⊕ ι)), φ (ϖ.via R) = R.map .snd := by
  have {ι : Type} [Finite ι] (Y : ϖ.Mod ι) : ∃ X, ∀ {κ : Type} [Finite κ] (R : L.Sub (κ ⊕ ι)), ϖ.via R = Y → X = R.map .snd :=
    let ⟨_, _, R, e⟩ := exists_via Y; ⟨R.map .snd, fun S h => eq_of_forall_ge_iff fun X => by rw [← ϖ.via_le_sub, ← ϖ.via_le_sub, e, h]⟩
  choose F e using @this
  have e {ι κ : Type} [Finite ι] [Finite κ] (R : L.Sub (κ ⊕ ι)) := e _ R rfl
  refine ⟨.mk' F (fun Y Z => ?_) (fun f Y => ?_) fun f Y => ?_, e⟩ <;> obtain ⟨_, _, R, rfl⟩ := exists_via Y
  · obtain ⟨_, _, S, rfl⟩ := exists_via Z
    simp only [inf_via, e]; ext; simp only [mem_inf, mem_map_snd, rel_inf, rel_comap_prod, Mat.one_app]
    exact ⟨fun ⟨_, a, b⟩ => ⟨⟨_, a⟩, _, b⟩, fun ⟨⟨u, a⟩, w, b⟩ => ⟨Sum.elim u w, by simp [a, b]⟩⟩
  · simp only [map_via, e]; ext; simp
  · simp only [comap_via, e]; ext; simp only [mem_comap, mem_map_snd, rel_comap_prod, Mat.one_app]

def span : Hom ϖ.lin L := ϖ.exists_span.choose
theorem span_via : ϖ.span (ϖ.via R) = R.map .snd := ϖ.exists_span.choose_spec R
theorem span_le {X} : ϖ.span Y ≤ X ↔ Y ≤ ϖ.sub X := by obtain ⟨_, _, R, rfl⟩ := exists_via Y; rw [span_via, via_le_sub]
@[simp] theorem span_plain : ϖ.span (ϖ.plain : ϖ.Mod ι) = ⊤ := top_unique fun x _ => ϖ.span_via.ge (mem_map_snd.2 ⟨x, by simp⟩)

@[simp] theorem span_sub (X : L.Sub ι) : ϖ.span (ϖ.sub X) = X := (ϖ.span_le.2 le_rfl).antisymm <|
  (ϖ.isProj X).range.ge.trans (forall_mem_iff.1 (has_sub.1 ((has_sub.2 (ϖ.isProj X).mem).mono (ϖ.span_le.1 le_rfl))))

theorem cols_eq_via : ϖ.cols a = ϖ.via a.graph := by rw [← relImage_plain, Hom.map_graph]; rfl
theorem span_cols : ϖ.span (ϖ.cols a) = a.range := by rw [cols_eq_via, span_via, ← relImage_top]; rfl

theorem range_value_le {a'} (m : Has (ϖ.via R) a) (h : HasValue ϖ.val a a') : a'.range ≤ (ϖ.val R).map .snd := by
  obtain ⟨u, i, m⟩ := has_via.1 m; obtain ⟨u', k⟩ := exists_value i
  exact Lin.Map.image_le_iff.2 fun w _ => Lin.Map.mem_preimage.2 (mem_map_snd.2
    ⟨_, k.rel_map h (HasValue.one.rel.2 (rfl (a := w))) R (by simp [m])⟩)

theorem exists_value_via (R : L.Sub (κ ⊕ ι)) : ∃ (a : L.Map (κ ⊕ ι) ι) (a' : _), Has (ϖ.via R) a ∧ HasValue ϖ.val a a' ∧ a'.range = (ϖ.val R).map .snd :=
  let ⟨_, h⟩ := exists_value (ϖ.isProj R).pol; ⟨_, _, ϖ.has_proj, h.mat_comp .snd, by simp [(ϖ.isProj R).value h]⟩

theorem exists_fib : ∃ φ : Lax ϖ.lin ϖ.Ω, ∀ {ι κ : Type} [Finite ι] [Finite κ] (R : L.Sub (κ ⊕ ι)), φ (ϖ.via R) = (ϖ.val R).map .snd := by
  have le {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] (R : L.Sub (κ ⊕ ι)) (S : L.Sub (μ ⊕ ν)) (f) (l : ϖ.via R ≤ (ϖ.via S).comap f) :
      (ϖ.val R).map .snd ≤ ((ϖ.val S).map .snd).comap f := by
    obtain ⟨a, a', m, h, e⟩ := ϖ.exists_value_via R
    simpa [← map_le_iff, e] using ϖ.range_value_le (has_comap.1 (m.mono l)) (h.mat_comp f)
  have {ι : Type} [Finite ι] (Y : ϖ.Mod ι) : ∃ X, ∀ {κ : Type} [Finite κ] (R : L.Sub (κ ⊕ ι)), ϖ.via R = Y → X = (ϖ.val R).map .snd :=
    let ⟨_, _, R, e⟩ := exists_via Y
    ⟨_, fun S h => ((le R S 1 (by simp [e, h])).trans (comap_one _).le).antisymm ((le S R 1 (by simp [e, h])).trans (comap_one _).le)⟩
  choose F e using @this
  refine ⟨⟨F, fun {ι} _ => ?_, fun {ι} _ => ?_, fun {_ _ _ _ f Y Z} l => ?_⟩, fun R => e _ R rfl⟩
  · rw [e ⊤ (⊤ : L.Sub (ι ⊕ ι)) (top_unique fun _ _ => ⟨0, .zero, fun _ => trivial⟩), Lax.map_top]
    exact top_unique fun _ _ => mem_map_snd.2 ⟨0, trivial⟩
  · simp [e ⊥ (⊥ : L.Sub (ι ⊕ ι)) (by simpa using ϖ.via_le_sub (R := (⊥ : L.Sub (ι ⊕ ι))) (X := ⊥))]
  obtain ⟨_, _, R, rfl⟩ := exists_via Y; obtain ⟨_, _, S, rfl⟩ := exists_via Z
  rw [e _ R rfl, e _ S rfl]; exact le R S f l

def fib : Lax ϖ.lin ϖ.Ω := ϖ.exists_fib.choose
theorem fib_via : ϖ.fib (ϖ.via R) = (ϖ.val R).map .snd := ϖ.exists_fib.choose_spec R

variable {ϖ}

theorem Has.le_fib {a'} (m : Has Y a) (h : HasValue ϖ.val a a') : a'.range ≤ ϖ.fib Y := by
  obtain ⟨_, _, R, rfl⟩ := exists_via Y; rw [fib_via]; exact ϖ.range_value_le m h

theorem exists_value_fib (Y : ϖ.Mod ι) : ∃ (μ : Type) (_ : Finite μ) (a : L.Map μ ι) (a' : _), Has Y a ∧ HasValue ϖ.val a a' ∧ a'.range = ϖ.fib Y := by
  obtain ⟨_, _, R, rfl⟩ := exists_via Y; rw [fib_via]; exact ⟨_, _, ϖ.exists_value_via R⟩

theorem fib_le {X} (h : ∀ (μ : Type) [Finite μ] (a : L.Map μ ι) a', Has Y a → HasValue ϖ.val a a' → a'.range ≤ X) : ϖ.fib Y ≤ X :=
  let ⟨_, _, _, _, m, k, e⟩ := exists_value_fib Y; e ▸ h _ _ _ m k

theorem fib_sub (X : L.Sub ι) : ϖ.fib (ϖ.sub X) = ϖ.val X := by
  obtain ⟨e, k⟩ := exists_value (ϖ.isProj X).pol
  exact (fib_le fun _ _ a a' m h => le_trans (by simpa using ϖ.val.image_le h ⊤) (ϖ.val.mono (forall_mem_iff.1 (has_sub.1 m)))).antisymm
    ((ϖ.isProj X).value k ▸ (has_sub.2 (ϖ.isProj X).mem).le_fib k)

theorem fib_inf_plain (Y : ϖ.Mod ι) : ϖ.fib (Y ⊓ ϖ.plain) = ϖ.fib Y :=
  (ϖ.fib.mono inf_le_left).antisymm (fib_le fun _ _ _ _ m h => (has_inf.2 ⟨m, has_plain.2 (.of_value h)⟩).le_fib h)

theorem fib_map (f : Mat ι κ) (l : Y ≤ ϖ.plain) : ϖ.fib (Y.map f) = (ϖ.fib Y).map f := (ϖ.fib.map_le ..).antisymm' <| fib_le fun _ _ a a' n h => by
  obtain ⟨b, m, rfl⟩ := has_map.1 n; obtain ⟨b', k⟩ := exists_value (has_plain.1 (m.mono l))
  simpa [h.unique (k.mat_comp f)] using map_mono f (m.le_fib k)

theorem exists_has_proj (Y : ϖ.Mod ι) : ∃ X, Has Y (ϖ.proj X) ∧ ϖ.val X = ϖ.fib Y := by
  obtain ⟨_, _, a, a', m, h, e⟩ := exists_value_fib Y
  obtain ⟨C, c⟩ := ϖ.constants.exists_isCompl (Class.HasMap.preimage (f := a') ((congrArg _ h).mp (ϖ.constants.value_mem_overfield a.graph)) (Class.bot _))
  obtain ⟨i, hi, l⟩ := exists_left_inv h c.disjoint
  have p := ϖ.isProj (a.image C); obtain ⟨q, k⟩ := exists_value p.pol
  have : Has Y (ϖ.proj (a.image C)) := by
    convert m.comp (hi.comp p.pol) using 1; ext1 w
    obtain ⟨u, m, e⟩ := Lin.Map.mem_image.1 (p.mem w); simp [← e, l u m]
  refine ⟨_, this, (p.value k ▸ this.le_fib k).antisymm (le_trans ?_ (ϖ.val.image_le h C))⟩
  rw [← e, Lin.Map.range, ← c.sup_eq_top, a'.image_sup, a'.image_preimage]; simp

theorem cols_proj (X : L.Sub ι) : ϖ.cols (ϖ.proj X) = ϖ.sub X ⊓ ϖ.plain :=
  (cols_le.2 (has_inf.2 ⟨has_sub.2 (ϖ.isProj X).mem, has_plain.2 (ϖ.isProj X).pol⟩)).antisymm <| le_of_has fun a m =>
    has_image.2 ⟨a, (has_inf.1 m).2, Lin.Map.ext fun w => (ϖ.isProj X).fix (has_sub.1 (has_inf.1 m).1 w)⟩

theorem pow_plain : (ϖ.plain : ϖ.Mod Unit).pow ι = ϖ.plain := Lin.Sub.ext fun (x : ι → L.Map Unit Unit) => by
  have e (i) : (col fun _ : Unit => x i) = (coord i).comp (col x) := by ext; simp [col_apply, coord]
  refine (mem_pow (L := ϖ.lin)).trans (.trans (forall_congr' fun _ => mem_iff_has) (.trans ?_ mem_iff_has.symm))
  simp only [has_plain]
  exact ⟨fun h => .of_rows fun i => e i ▸ h i, fun h i => (congrArg _ (e i)).mpr ((Integral.ofMat _).comp h)⟩

@[simp] theorem has_move {g} : Has (ϖ.move g Y) ((perm g).onMap a) ↔ Has Y a := by unfold move; exact (ϖ.exists_move g Y).choose_spec a

@[simp] theorem move_sub (g) (X : L.Sub ι) : ϖ.move g (ϖ.sub X) = ϖ.sub (perm g X) :=
  has_ext ((onMap_perm_surjective g).forall.2 fun _ => by simp only [has_move, has_sub, forall_mem_perm])

@[simp] theorem move_plain (g) : ϖ.move g (ϖ.plain : ϖ.Mod ι) = ϖ.plain := has_ext ((onMap_perm_surjective g).forall.2 (by simp))
theorem move_via (g) : ϖ.move g (ϖ.via R) = ϖ.via (perm g R) := by simp [← relImage_plain]
theorem move_cols (g) : ϖ.move g (ϖ.cols a) = ϖ.cols ((perm g).onMap a) := by rw [cols_eq_via, cols_eq_via, move_via, Hom.map_graph]
theorem move_inv (g) (Y : ϖ.Mod ι) : ϖ.move g⁻¹ (ϖ.move g Y) = Y := by obtain ⟨_, _, R, rfl⟩ := exists_via Y; simp [move_via]

theorem fib_move (g) (Y : ϖ.Mod ι) : ϖ.fib (ϖ.move g Y) = perm g (ϖ.fib Y) := by
  obtain ⟨_, _, R, rfl⟩ := exists_via Y; rw [move_via, fib_via, fib_via, ϖ.point.map_perm, Hom.map_map]

theorem twist_eq : ϖ.twist t Y = (ϖ.act (ϖ t • 1)).image Y := by unfold twist; rfl
theorem has_twist : Has (ϖ.twist t Y) a ↔ Has Y ((ϖ t)⁻¹ • a) := by simp [twist_eq, ← eq_inv_smul_iff₀ (ϖ.ne_zero t)]

theorem Has.smul {z : Scalars L} (h : Has Y a) (i : pol ϖ.val (Scalars.val z) ≤ 0) : Has Y (z • a) := by
  simpa using h.comp (b := z • 1) ((pol_smul_le i _).trans pol_one.le)

@[simp] theorem twist_twist : ϖ.twist s (ϖ.twist t Y) = ϖ.twist (s + t) Y := has_ext fun a => by
  have := ϖ.ne_zero s; have := ϖ.ne_zero t; have := ϖ.ne_zero (s + t)
  simp only [has_twist]
  refine ⟨fun h => cast ?_ (h.smul (ϖ.mul_le s t)), fun h => cast ?_ (h.smul (ϖ.le_mul s t))⟩ <;> simp only [smul_smul] <;> congr 2 <;> field_simp

@[simp] theorem twist_zero : ϖ.twist 0 Y = Y := has_ext fun a => by
  have := has_twist (t := 0) (Y := ϖ.twist 0 Y) (a := ϖ 0 • a)
  rwa [twist_twist, add_zero, has_twist, inv_smul_smul₀ (by simp), Iff.comm] at this

theorem twist_le (p : 0 ≤ t) : ϖ.twist t Y ≤ Y := by
  obtain rfl | p := p.eq_or_lt
  exacts [twist_zero.le, le_of_has fun a m => by simpa using (has_twist.1 m).smul (ϖ.zero p).pol_eq.le]

theorem twist_image {f : L.Map ι κ} : ϖ.twist t ((ϖ.act f).image Y) = (ϖ.act f).image (ϖ.twist t Y) := has_ext (by simp [twist_eq])
theorem twist_preimage {f : L.Map κ ι} : ϖ.twist t ((ϖ.act f).preimage Y) = (ϖ.act f).preimage (ϖ.twist t Y) := has_ext (by simp [-Hom.map_preimage, has_twist])
theorem twist_cols : ϖ.twist t (ϖ.cols a) = ϖ.cols (ϖ t • a) := has_ext (by simp [twist_eq])
theorem twist_sub {X : L.Sub ι} : ϖ.twist t (ϖ.sub X) = ϖ.sub X := has_ext (by simp [has_twist, smul_mem_iff])

theorem preimage_smul : (ϖ.act (ϖ t • 1)).preimage Y = ϖ.twist (-t) Y := has_ext fun a => by
  simpa using has_twist (t := t) (Y := ϖ.twist (-t) Y) (a := ϖ t • a)

end RankTwoForms.Prevaluation
