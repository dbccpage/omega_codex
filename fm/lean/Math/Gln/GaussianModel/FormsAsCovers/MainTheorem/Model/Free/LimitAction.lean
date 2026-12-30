import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.VolumeScaling
import Gln.GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.KoszulComplex

noncomputable section
namespace FormsAsCovers.Summit.Free
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Tests.Sec

section
open Finset Cover.Model RamanujanBound.Koszul
variable {K E Λ M : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {r : ℕ} {X : Variety K E r} {L Q : Val E → ℝ} {x : Fin (r + 1) → Cen X} [Ring Λ] [AddCommGroup M]
  [Module Λ M] [Module X.Lim M] {N : (Val E → ℝ) → Submodule Λ M}

theorem exactMod_of_params (ex : ExactFrom N 0) (act : ∀ {D D' s v}, s ∈ X.𝒜 D → v ∈ N D' → s • v ∈ N (D + D')) (l : IsPolytope L) (h : IsParams X L x)
    (q : IsPolytope Q) : ExactMod x (fun a => N (Q + a • L)) ⊥ 0 := by
  obtain ⟨s, le, ge⟩ : ∃ s : Finset E, (∀ (j : s) (G : Val E), G j ≤ L G) ∧ ∀ G : Val E, ∃ j : s, L G ≤ G j := by
    obtain ⟨s, n, rfl⟩ := l
    exact ⟨s, fun j G => le_sup' G j.2, fun G => let ⟨j, m, e⟩ := exists_mem_eq_sup' n G; ⟨⟨j, m⟩, e.le⟩⟩
  let : LinearOrder s := .lift' _ s.equivFin.injective
  have cast {D D' v} (m : v ∈ N D) (e : D = D') : v ∈ N D' := e ▸ m
  have raises {f : Cen X} (m : f.1 ∈ X.𝒜 L) : Raises (fun a => N (Q + a • L)) f := fun a v h => cast (act m h) (by module)
  refine exactMod_of_torsion (u := fun j : s => cenUnit X j) (e := r + 1) (raises <| h.mem ·) (fun j => raises (X.unit_mem (le j))) (exactMod_iff.2 fun a c m z => ?_) fun j a c m z => ?_
  · have e (T : Finset s) : 0 + (Q + a • L) + ∑ _ ∈ T, L = Q + (a + #T) • L := by rw [sum_const]; module
    obtain ⟨b, k, eq⟩ := ex.koszul (cenUnit X) (fun φ P _ v m => cast (act (X.unit_mem fun _ => le_rfl) m) (add_comm ..)) (φ := fun j : s => j.1) (fun _ => l) le ge (q.add (l.nsmul a))
      (c := c) (fun T => e T ▸ m T) z
    exact ⟨b, fun T => cast (k T) (e T), eq⟩
  obtain ⟨b, mb, e⟩ := reaches h (le j)
  refine ⟨∑ i, contract i (b i • c), fun S => ?_, funext fun S => ?_⟩
  · rw [Finset.sum_apply]
    refine sum_mem fun i _ => ?_
    rw [contract]; split_ifs with n
    exacts [zero_mem _, zsmul_mem (cast (act (mb i) (m _)) (by rw [card_insert_of_notMem n]; module)) _]
  have (i : Fin (r + 1)) : d x (contract i (b i • c)) S = ((x i).1 * b i) • c S := by
    have zero : d x (b i • c) = 0 := (d_comp x (DistribSMul.toLinearMap (Cen X) M (b i)) c).trans (by simp [z])
    have := d_contract x i (b i • c) S
    rw [zero, show contract i 0 S = (0 : M) by simp [contract], add_zero] at this
    exact this.trans (mul_smul (x i).1 (b i) (c S)).symm
  simp only [map_sum, Finset.sum_apply, this, ← sum_smul, e, AddChar.map_nsmul_eq_pow]; rfl

end

section
variable {K F : Type} [OpField K] [OpField F] [Consts K F] {κ : ℕ × ℕ → ℕ}

def flatten₂ : UltraPower (UltraPower F late) late →+* UltraPower F iteratedPairUltrafilter := mk₂.liftOfSurjective mk₂_surjective
  ⟨UltraPower.mk iteratedPairUltrafilter, fun _ e => ((UltraPower.mk_eq_mk iteratedPairUltrafilter).2 (mk₂_eq_iff.1 (e.trans mk₂.map_zero.symm))).trans (map_zero _)⟩

def flatten₃ : UltraPower (UltraPower (UltraPower F late) late) late →+* UltraPower F tripleUltrafilter := mk₃.liftOfSurjective mk₃_surjective
  ⟨UltraPower.mk tripleUltrafilter, fun _ e => ((UltraPower.mk_eq_mk tripleUltrafilter).2 (mk₃_eq_iff.1 (e.trans mk₃.map_zero.symm))).trans (map_zero _)⟩

@[simp] theorem flatten₂_mk (a : _ → F) : flatten₂ (mk₂ a) = .mk iteratedPairUltrafilter a := RingHom.liftOfRightInverse_comp_apply ..
@[simp] theorem flatten₃_mk (a : _ → F) : flatten₃ (mk₃ a) = .mk tripleUltrafilter a := RingHom.liftOfRightInverse_comp_apply ..

attribute [irreducible] flatten₂ flatten₃

scoped instance twice : Module (UltraPower (UltraPower F late) late) (Ambient K F iteratedPairUltrafilter κ) := .compHom _ (ev.comp (flatten₂ (F := F)))

scoped instance instSMulCommClassUltraPowerNatLateMulOppositeValuesAmbientProdLater_gaussianModel : SMulCommClass (UltraPower (UltraPower F late) late) (Values K)ᵐᵒᵖ (Ambient K F iteratedPairUltrafilter κ) := ⟨fun s c v => smul_comm (ev (flatten₂ s)) c v⟩

theorem mk₂_smul (s z : ℕ × ℕ → F) : mk₂ s • Ambient.mk K iteratedPairUltrafilter κ z = Ambient.mk K iteratedPairUltrafilter κ fun q => ev (ev (s q)) * z q := by
  change ev (flatten₂ (mk₂ s)) • Ambient.mk K iteratedPairUltrafilter κ z = _
  rw [flatten₂_mk, ev_mk, Ambient.mk_smul]

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {r : ℝ} (pos : 0 < r) (n : ℕ)

abbrev stage : Chart Y.C Y.Fn (X.E n) d := (((X.chart n).map Y.change).map ((Change.ultra _ _ late).trans (.ultra _ _ late))).scale pos

variable {n} {Q R : Val (X.E n) → ℝ}

theorem pad_stage (i) : (stage Y pos n).variety.pad Q i = Y.embed '' (Y.variety n).pad Q i := ((X.chart n).map Y.change).pad_map (K := Y.K) (K' := Y.C) Y.embed Q i

theorem vol_stage (q : IsPolytope Q) : (stage Y pos n).variety.vol Q = r * (X.chart n).variety.vol Q :=
  (Chart.vol_scale _ pos q).trans (congrArg _ ((Chart.vol_map ..).trans (Chart.vol_map ..)))

theorem tendsto_stage : Tendsto (Y.embed '' ·) ((Y.variety n).sections Q) ((stage Y pos n).variety.sections Q) :=
  ((((X.chart n).map Y.change).change ((Change.ultra Y.K Y.F late).trans (.ultra _ _ late))).tendsto_sections Q).mono_right (Padding.sections_scale _ pos Q).ge

variable (n) in
abbrev Level : Type := Ambient Y.C Y.Fn iteratedPairUltrafilter ((stage Y pos n).κ ·.2)

abbrev level (Q : Val (X.E n) → ℝ) : Submodule (Values Y.C)ᵐᵒᵖ (Level Y pos n) := (stage Y pos n).variety.Γ Q

variable {Y pos} {v : Level Y pos n}

theorem slow_mem {a} : Y.IsSlow n Q a → v ∈ level Y pos R → mk₂ a • v ∈ level Y pos (Q + R) := fun ⟨N, lim, span⟩ m => by
  set Z := (stage Y pos n).variety
  refine (Submodule.mem_iInf _).2 fun t => (Submodule.mem_iInf _).2 fun p => ?_
  obtain ⟨z, mz, rfl⟩ := (Z.space_eq (R + (t / 2) • Z.H)).le (Z.Γ_le_space (half_pos p) (fun _ => le_rfl) m)
  rw [Pads.space_eq]
  refine Ambient.of_le_of (A := fun q => tens (Y.embed '' N q.1) (Z.pad (R + (t / 2) • Z.H) q.2)) (fun ε e => ?_) ⟨_, fun q => ?_, (mk₂_smul a z).symm⟩
  · rw [show Q + R + t • Z.H = Q + (R + (t / 2) • Z.H) + (t / 2) • Z.H by module]
    exact eventually_pair_iff_eventually_eventually.2 (((tendsto_stage Y pos).comp lim).eventually (Z.eventually_excess Q _ (half_pos p) e))
  refine Submodule.mem_comap (f := lmul Y.C _).1 (Submodule.span_le.2 ?_ (mz q))
  rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
  simpa only [map_mul] using! ev_mem_span (ev_mul_mem (fun _ k => Submodule.subset_span (mul_mem_tens k m)) (span q))

theorem smul_mem_level {s : UltraPower (UltraPower Y.Fn late) late} (h : s ∈ (Y.flat.variety n).𝒜 Q) (m : v ∈ level Y pos R) : s • v ∈ level Y pos (Q + R) := by
  obtain ⟨p, q, a, b, u, e⟩ := Model.Over.exists_slow h
  obtain ⟨w, k, rfl⟩ := (map_Γ_eq (stage Y pos n).axioms (D := R) (f := DistribSMul.toLinearMap (Values Y.C)ᵐᵒᵖ (Level Y pos n) (mk₂ q)) u.smul_bijective.1
    (Submodule.map_le_iff_le_comap.2 fun _ m => (congrArg (level Y pos) (zero_add R)).le (slow_mem b m))).ge m
  exact Set.mem_of_eq_of_mem ((mul_smul ..).symm.trans (congrArg (· • (w : Level Y pos n)) e)) (slow_mem a k)

end FormsAsCovers.Summit.Free
