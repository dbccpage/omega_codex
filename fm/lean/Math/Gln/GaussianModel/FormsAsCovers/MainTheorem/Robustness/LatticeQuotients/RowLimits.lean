import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Presentation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.BoundedRank

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Submodule FormsAsCovers.Summit.Robustness.Bridge
open Grand.Variety (Consts ev od)
open QuaternionForms (consts Gauge)
open scoped ENNReal NNReal Grand.Volume

namespace Bridge.Shadow.Maps
variable {I M M' N N' : Type} {R U U' V V' : I → Type} [∀ q, Ring (R q)] {T : Bridge.Limit R} [∀ q, AddCommGroup (V q)] [∀ q, Module (R q) (V q)] [∀ q, AddCommGroup (V' q)]
  [∀ q, Module (R q) (V' q)] [AddCommGroup M] [Module (∀ q, R q) M] [AddCommGroup M'] [Module (∀ q, R q) M'] {S₁ S₂ : Shadow M T V} {S₁' S₂' : Shadow M' T V'} {g φ g' φ'}

theorem pi (Ω : Type) [Fintype Ω] (h : S₁.Maps S₂ g φ) : (S₁.pi Ω).Maps (S₂.pi Ω) (g · |>.compLeft Ω) (φ.compLeft Ω) := by
  refine ⟨by simp only [Bridge.Limit.len, Bridge.map_pi, Gauge.pi, ultralimit_sum]; exact Finset.sum_eq_zero fun _ _ => h.near, T.cls_surjective.forall.2 fun x m => funext fun ω => ?_⟩
  exact h.eq _ (T.map_mem (X := (S₁.pi Ω).top) (Y := S₁.top) (g := fun q => LinearMap.proj (R := R q) (φ := fun _ : Ω => V q) ω)
    (T.len_of_le fun _ => map_le_iff_le_comap.2 fun _ m => by exact m ω trivial) m)

theorem prod (h : S₁.Maps S₂ g φ) (k : S₁'.Maps S₂' g' φ') : (S₁.prod S₁').Maps (S₂.prod S₂') (fun q => (g q).prodMap (g' q)) (φ.prodMap φ') :=
  ⟨null_le h.near k.near fun q => by dsimp only; rw [LinearMap.prodMap_map_prod, (T.ℓ q).prod], T.cls_surjective.forall.2 fun _ m =>
    Prod.ext (h.eq _ (T.map_mem (S₁.fst S₁').near m)) (k.eq _ (T.map_mem (S₁.snd S₁').near m))⟩
end Bridge.Shadow.Maps

namespace Middle
variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P Λ : Type} [Ring Λ] [Divisors P] {d N k l l' ν J : ℕ}
  {a t : ℚ} {g : c.𝔾}

abbrev turned (B : Body Λ k c.M.X) (g : c.𝔾) : Body Λ k c.M.X := { B with act := B.act.comp (c.act g).toRingHom }

theorem span_turned (B : Body Λ k c.M.X) (A : Set (Row c.R k Unit)) (t) : (turned B g).span A t = B.span ((·.along (c.act g)) '' A) t := by
  simp only [Body.span, iSup_image, Body.mat, ← Variety.map_oddEmbedding]; rfl

theorem isTie_turned_of_isTie_along_inv {B : Body Λ k c.M.X} {G M Z μ} {φ : ℚ → Fin J → _} (h : B.IsDirectSumOfModel G M Z (along μ g⁻¹) φ) : (turned B g).IsDirectSumOfModel G M Z μ φ := by
  have e (s) : c.act g⁻¹ (c.act g s) = s := by rw [c.act_act, inv_mul_cancel, c.act_one]
  exact ⟨fun {a b z} m x y l ξ => by simpa only [e] using! h.comm (z := c.act g z) (Set.mem_of_eq_of_mem (s := μ.𝓡.sec _) (e z) m) x y l ξ, h.lat, h.nil,
    fun x y => by simpa only [map_one] using h.ker x y⟩

variable {X : Summit.Model P d} [Consts (Legs c) X.self.Fn] {far : Bool} {E : Scene c X N far} {p : Range c} {K : ℝ≥0} {η₀ η : ℝ} {𝓐 : Finset (Op (Sht (matrices Ω) n))}
  {s : Scheme.Size k l l' p.𝓓} (Y : ShortPresentation p K η₀ 𝓐 s ν η) {D : Input E p.T p.m} (B : D.Built Y.slow s)

variable (E g) in
structure Framed (𝓢 : Set (ℚ × c.R)) where
  μ : ScaledLengthModel c.M.X
  {j J : ℕ}
  ε : Fin (j + 1) ≃ Fin ν × Fin J
  C : Chart c.R j
  F : E.Z.Framing (S := (E.F · |>.whole)) E.Q E.f E.clock (E.F · |>.gens) (fractions E.S E.𝓔) E.T 1 (along μ g⁻¹) J
  has : Y.In p.T p.τ μ
  mem : ∀ x ∈ 𝓢, x.2 ∈ (sections c.R).sec x.1 → ev x.2 ∈ μ.𝓡.sec x.1
  works (D : Input E p.T p.m) (b) : Works p η₀ 𝓐 Y.toScheme μ C (D.ambient b) E.T.G

variable (E g) in
theorem nonempty_framed (pos : 0 < ν) {𝓢 : Set (ℚ × c.R)} (count : 𝓢.Countable) : Nonempty (Framed g E Y 𝓢) := by
  obtain ⟨μ, J, eq, charts, has, mem⟩ := exists_comapScaledLengthModel one_pos (Y.charts.and ((Y.slow.eventually p.τ).and (scaledLengthModels_ring (Graded.eventually_subset
    (F := Prod.map id ev '' (𝓢 ∩ (sections c.R).all)) (Set.image_subset_iff.2 fun _ m => move_sec _ m.2) ((count.mono Set.inter_subset_left).image _)))))
  obtain ⟨j, e⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero pos.ne' (Nat.cast_ne_zero.1 (left_ne_zero_of_mul_eq_one eq)))
  obtain ⟨C, -, works⟩ := charts j (by rw [← Nat.cast_add_one, ← e, Nat.cast_mul, mul_assoc, eq, mul_one])
  exact ⟨μ, (finCongr e.symm).trans finProdFinEquiv.symm, C, (E.free.relative.nonempty_frames E.free.holds E.free.tame (along μ g⁻¹) eq).some, has,
    fun x a b => mem ⟨x, ⟨a, b⟩, rfl⟩, fun D b => works ⟨_, le_add_left (D.small b), D.free b⟩⟩

variable (c a) in
abbrev seed (src : Option (Fin k)) : Row c.R k Unit := ⟨src, a, fun _ _ => c.Θ a⟩

abbrev relations (M : Presentation c.R Λ k) : Set (Row c.R k Unit) := .range fun r => ⟨some r, M.deg r, fun _ => M.q r⟩

theorem relations_eq {A A' : Ambient c.R Λ} {Y : Scheme c.R k l} (I : Y.Input A t) (I' : Y.Input A' t) (o) : relations ((I.present s).side o) = relations ((I'.present s).side o) :=
  congrArg Set.range (funext fun r => by dsimp only; generalize s.index r = i; cases i <;> rfl)

theorem rows_along {A : Set (Row c.R k Unit)} (h : Rows A) : Rows ((·.along (c.act g)) '' A) :=
  ⟨h.1.image _, Set.forall_mem_image.2 fun x m => (h.2 x m).imp_right fun k o i => (c.act_mem g).2 (k o i)⟩

variable (E g) in
abbrev moved (A : Set (Row c.R k Unit)) := E.terms.row '' ((·.along (c.act g)) '' A)

namespace Input.Built
abbrev lattices (b) := (B.C b).lattices E.free E.nested
abbrev body (b) := (B.lattices Y b).body E.free.holds ((B.C b).lat E.Q) (E.clock.fst.row E.Q (lattice (S := (E.F · |>.whole)) (E.F · |>.gens) D.times ∅ (B.C b).nil))

abbrev shadow (t b) := (((B.lattices Y b).shadow t).pi Unit).pi (Fin ν)

theorem is_span {A} (rows : Rows A) (t b) :
    (((B.lattices Y b).shadow t).pi Unit).IsUltralimitOf (rowSpan E.clock.fst (pairs (S := (E.F · |>.whole)) E.Z E.clock (E.F · |>.gens) D.times).x ((B.C b).lat E.Q) (moved g E A) t) ((turned (B.body Y b) g).span A t) :=
  ((B.C b).is_span E.free E.nested (E.terms.good_row (rows_along rows)) t).congr
    (.of_eq ((span_turned ..).trans (congrArg ((B.body Y b).span · t) (E.terms.limit_row (rows_along rows)).symm)))

theorem is_top {A} (rows : Rows A) (R t b) : (((B.lattices Y b).shadow t).pi Unit).IsUltralimitOf (B.sheet.top ⟨0, moved g E A, R⟩ t b) ((turned (B.body Y b) g).span A t) := by
  classical
  have := B.rows.same_span E.free E.nested (fun _ => rfl) (B.eq · |>.2.2.1) (E.terms.good_row (rows_along (g := g) rows)).1 0 t b
  rw [sub_zero] at this; exact (B.is_span Y rows t b).of_same this

theorem is_bot {A} (rows : Rows A) (R t b) :
    (((B.lattices Y b).shadow t).pi Unit).IsUltralimitOf (B.sheet.bot ⟨0, R, moved g E A⟩ t b) ((turned (B.body Y b) g).span A t ⊔ pi .univ fun _ => (B.body Y b).nil t) := by
  classical
  have := B.rows.same_bot E.free E.nested (fun _ => rfl) (B.eq · |>.2.2.1) (F := ⟨0, R, moved g E A⟩) (E.terms.good_row (rows_along rows)).1 t b
  simp only [sub_zero] at this
  exact ((B.is_span Y rows t b).sup (((B.lattices Y b).is_sub (E.T.len_of_le fun q => (D.times q).prod_mono le_rfl ((B.C b).le q).1)).pi Unit)).of_same this
end Input.Built

namespace Framed
set_option maxHeartbeats 800000
variable {Y} {𝓢 : Set (ℚ × c.R)} (F : Framed g E Y 𝓢)

abbrev φ (b t l) := (B.lattices Y b).action.far ∘ₗ E.T.map (fun q => (D.times q).mul (F.F.v t q.1 l)) ∘ₗ (B.C b).ι
abbrev ψ (t : ℚ) (b) : Fin (F.j + 1) → (D.ambient b).Γ Y.ω →ₗ[∀ q, E.R q] Fin ν → Unit → (B.lattices Y b).action.Far := copy F.ε (F.φ B b t)

theorem translatedInterior_comparison (b) : (turned (B.body Y b) g).IsDirectSumOfModel E.T.G (D.whole Y.slow s b) (D.input Y.slow b).map.ker F.μ (F.φ B b) := isTie_turned_of_isTie_along_inv ((B.C b).ultralimit_comparison E.free E.nested F.F)

include F in
theorem rows_seed (pos : 0 ≤ a) (src : Option (Fin J)) : Rows {seed c a src} := ⟨Set.finite_singleton _, by rintro _ rfl; exact ⟨pos, fun _ _ => F.μ.is.le _ (F.has.theta a pos)⟩⟩

theorem has_rows {A : Ambient c.R Λ} (I : Y.Input A p.T) (pT : 0 ≤ p.T) (o r) : 0 ≤ (I.present s).deg r ∧ ∀ i, (I.present s).q o r i ∈ F.μ.𝓡.sec ((I.present s).deg r) := by
  refine ⟨?_, padded_rec (zero_mem _) ?_⟩ <;> dsimp only <;> obtain r | j | j | t | _ := s.index r
  exacts [(Y.slow.deg r).1.1, le_rfl, add_nonneg pT Y.slow.pos.le, le_rfl, le_rfl, F.has.eqs r, fun _ => iteInduction (motive := (· ∈ F.μ.𝓡.sec 0)) (fun _ => Graded.one_mem _) fun _ => zero_mem _,
    iteInduction (motive := fun q : Fin l → c.R => ∀ i, q i ∈ F.μ.𝓡.sec (p.T + Y.w)) (fun _ => F.has.row) fun _ _ => zero_mem _, fun _ => zero_mem _, fun _ => zero_mem _]

include F in
theorem rows_relations {A : Ambient c.R Λ} (I : Y.Input A p.T) (pT : 0 ≤ p.T) (o) : Rows (relations ((I.present s).side o)) :=
  ⟨Set.finite_range _, Set.forall_mem_range.2 fun r => (F.has_rows I pT o r).imp_right fun h _ i => F.μ.is.le _ (h i)⟩

theorem is_top (pos : 0 ≤ a) (le : t + a ≤ p.τ) (R b) : (B.shadow Y (t + a) b).IsUltralimitOf (fun q => pi .univ fun _ => B.sheet.top ⟨0, moved g E {seed c a none}, R⟩ (t + a) b q)
    (Chart.left (A := D.ambient b) (F.ψ B (t + a) b) ((D.ambient b).im (F.μ.π t (t + a) (c.Θ a)) ((D.ambient b).Γ Y.ω))) :=
  ((B.is_top Y (F.rows_seed pos none) R _ b).pi _).congr ((F.translatedInterior_comparison B b).same_top F.ε (c.Θ_scalar _) pos (F.has.theta a pos) (le.trans F.has.top))

theorem is_bot (pT : 0 ≤ p.T) (le : t ≤ p.τ) (R o b) :
    (B.shadow Y t b).IsUltralimitOf (fun q => pi .univ fun _ => B.sheet.bot ⟨0, R, moved g E (relations (((D.input Y.slow b).present s).side o))⟩ t b q)
      (Chart.left (A := D.ambient b) (F.ψ B t b) (Y.rels (D.ambient b) F.μ.π t ⊔ Y.rows (D.ambient b) F.μ.π p.T ((D.input Y.slow b).Z o) t)) :=
  ((B.is_bot Y (F.rows_relations _ pT o) R t b).pi _).congr ((F.translatedInterior_comparison B b).same_bot F.ε Y.size o (F.has_rows _ pT o) (le.trans F.has.top))

theorem span_gens {A : Ambient c.R Λ} (I : Y.Input A t) {r} (e : s.index r = .gens) (x) : letI M := ((A.whole Y.ω).joint (I.line <| s.index ·)).side false
    (coeffs M r).map (Layer.lin M.const fun _ => x) = (A.im x (Y.toScheme.gens A)).comap (A.Γ Y.ω).subtype := by
  refine ((A.whole Y.ω).span_eq (I.line <| s.index ·) false r (I.line_le s Y.size _) (x := fun _ => x) fun _ _ => rfl).trans ((Submodule.map_id _).trans (congrArg _ ?_))
  rw [e]
  have val (ξ : Fin 1 → A.V) : A.row (fun _ => x.1) ξ = A.act x (ξ 0) := by simp [Ambient.row]
  apply le_antisymm <;> rintro _ ⟨ξ, m, rfl⟩
  exacts [⟨_, m (0 : Fin 1) trivial, (val ξ).symm⟩, ⟨fun _ => ξ, fun _ _ => m, val _⟩]

theorem is_gens (pos : 0 ≤ a) (le : t + a ≤ p.τ) {r} (e : s.index r = .gens) (b) :
    (B.shadow Y (t + a) b).IsUltralimitOf (fun q => pi .univ fun _ => B.sheet.top ⟨0, moved g E {seed c a (some r)}, ∅⟩ (t + a) b q)
      (Chart.left (A := D.ambient b) (F.ψ B (t + a) b) ((D.ambient b).im (F.μ.π t (t + a) (c.Θ a)) (Y.toScheme.gens (D.ambient b)))) := by
  refine ((B.is_top Y (F.rows_seed pos _) ∅ _ b).pi _).congr ((Same.of_eq (left_copy (A := D.ambient b) ..)).trans (.pi (.trans (.of_eq (iSup_congr fun l =>
    congrArg (map ((F.φ B b (t + a) l).compLeft Unit)) ?_)) ((F.translatedInterior_comparison B b).span (M := D.whole Y.slow s b) (M' := ((D.input Y.slow b).present s).side false) (p := (D.input Y.slow b).map)
      (by rintro _ rfl; exact ⟨pos, fun _ _ => F.has.theta a pos⟩) (le.trans F.has.top)))))
  refine ((congrArg _ (span_gens (D.input Y.slow b) e _).symm).trans (map_comp ..).symm).trans (.trans ?_ iSup_singleton.symm)
  simp only [Row.span, add_sub_cancel_right, od, move_scalar (c.Θ_scalar _)]; rfl
end Framed
end FormsAsCovers.Summit.Robustness.Middle
