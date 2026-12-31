import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.SubspaceLimit
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.IteratedLimit
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {I ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {θ c c' : ℝ}

theorem map_prod_comp_add {L : Lin} (f : Mat ι κ) (X : L.Sub ι) (Y : L.Sub κ) : (X.prod Y).map (f.comp .fst + .snd) = X.map f ⊔ Y := by
  ext; simp [Lin.Sub.mem_sup, (Equiv.sumArrowEquivProdArrow ι κ L.M).symm.surjective.exists, and_assoc]

namespace ValuedLimit
variable {𝒰 : Ultrafilter I} {F : I → Lin} [∀ i, Tensor (F i)] {t : ∀ i, Tests (F i)} (V : ValuedLimit 𝒰 F t)

section
variable (f : Mat ι κ) (X Y : ∀ i, (F i).Sub ι) [HasLim X] [HasLim Y]

theorem depths_test : Depths 𝒰 (fun i θ => t i θ f (X i)) (test · f (V.lim X)) (rk ((red (V.lim X)).map f)) (rk ((V.lim X).map f)) :=
  ⟨V.tendsto_test f X, fun p => rk_map_red_le_test _ _ p, fun p => test_le_rk_map _ _ p, tendsto_test_zero .., tendsto_test_atTop ..⟩

theorem depths_excess : Depths 𝒰 (fun i θ => (t i).exc θ (X i) (Y i)) (excMod · (V.lim X) (V.lim Y)) (exc (red (V.lim X)) (red (V.lim Y)))
    (exc (V.lim X) (V.lim Y)) := by
  have h := (V.depths_test (.fst + .snd : Mat (ι ⊕ ι) ι) fun i => (X i).prod (Y i)).sub (V.tendsto_rk Y)
  exact Depths.congr h (fun θ p => by rw [lim_prod, excMod_eq_test _ _ p])
    (by rw [lim_prod, Lax.map_prod, ← Lin.Sub.sup_eq_map, exc, red.rk_eq]) (by rw [lim_prod, ← Lin.Sub.sup_eq_map, exc])

theorem depths_dist : Depths 𝒰 (fun i θ => (t i).dist θ (X i) (Y i)) (distMod · (V.lim X) (V.lim Y)) (dist (red (V.lim X)) (red (V.lim Y)))
    (dist (V.lim X) (V.lim Y)) := by
  rw [dist_eq_excess_add_excess, dist_eq_excess_add_excess]; exact (V.depths_excess X Y).add (V.depths_excess Y X)

theorem tendsto_test_lim (p : 0 < θ := by positivity) : Tendsto (fun i => t i θ f (X i)) 𝒰 (𝓝 (test θ f (V.lim X))) := V.tendsto_test f X p

theorem tendsto_excMod (p : 0 < θ := by positivity) : Tendsto (fun i => (t i).exc θ (X i) (Y i)) 𝒰 (𝓝 (excMod θ (V.lim X) (V.lim Y))) :=
  (V.depths_excess X Y).tendsto p

theorem tendsto_distMod (p : 0 < θ := by positivity) : Tendsto (fun i => (t i).dist θ (X i) (Y i)) 𝒰 (𝓝 (distMod θ (V.lim X) (V.lim Y))) :=
  (V.depths_dist X Y).tendsto p

end

variable {f : Mat ι κ} {X Y : ∀ i, (F i).Sub ι} {Z : ∀ i, (F i).Sub κ} {R : ∀ i, (F i).Sub (ι ⊕ κ)} [HasLim X] [HasLim Y] [HasLim Z] [HasLim R]

theorem test_lim_eq (h : Tendsto (fun i => t i θ f (X i)) 𝒰 (𝓝 c)) (p : 0 < θ := by positivity) : test θ f (V.lim X) = c :=
  tendsto_nhds_unique (V.tendsto_test f X p) h

theorem test_lim_le (h : ∀ᶠ i in 𝒰, t i θ f (X i) ≤ c) (p : 0 < θ := by positivity) : test θ f (V.lim X) ≤ c :=
  le_of_tendsto (V.tendsto_test f X p) h

theorem le_test_lim (h : ∀ᶠ i in 𝒰, c ≤ t i θ f (X i)) (p : 0 < θ := by positivity) : c ≤ test θ f (V.lim X) :=
  ge_of_tendsto (V.tendsto_test f X p) h

theorem excMod_lim_le (h : ∀ᶠ i in 𝒰, (t i).exc θ (X i) (Y i) ≤ c) (p : 0 < θ := by positivity) : excMod θ (V.lim X) (V.lim Y) ≤ c :=
  le_of_tendsto (V.tendsto_excMod X Y p) h

theorem le_excMod_lim (h : ∀ᶠ i in 𝒰, c ≤ (t i).exc θ (X i) (Y i)) (p : 0 < θ := by positivity) : c ≤ excMod θ (V.lim X) (V.lim Y) :=
  ge_of_tendsto (V.tendsto_excMod X Y p) h

theorem distMod_lim_le (h : ∀ᶠ i in 𝒰, (t i).dist θ (X i) (Y i) ≤ c) (p : 0 < θ := by positivity) : distMod θ (V.lim X) (V.lim Y) ≤ c :=
  le_of_tendsto (V.tendsto_distMod X Y p) h

theorem le_distMod_lim (h : ∀ᶠ i in 𝒰, c ≤ (t i).dist θ (X i) (Y i)) (p : 0 < θ := by positivity) : c ≤ distMod θ (V.lim X) (V.lim Y) :=
  ge_of_tendsto (V.tendsto_distMod X Y p) h

theorem rk_map_le_iff : rk ((V.lim X).map f) ≤ c ↔ ∀ θ > 0, ∀ ε > 0, ∀ᶠ i in 𝒰, t i θ f (X i) ≤ c + ε := (V.depths_test f X).top_le_iff
theorem le_rk_map_iff : c ≤ rk ((V.lim X).map f) ↔ ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in 𝒰, c ≤ t i θ f (X i) + ε := (V.depths_test f X).le_top_iff

theorem excess_lim_le_iff : exc (V.lim X) (V.lim Y) ≤ c ↔ ∀ θ > 0, ∀ ε > 0, ∀ᶠ i in 𝒰, (t i).exc θ (X i) (Y i) ≤ c + ε := (V.depths_excess X Y).top_le_iff
theorem le_excess_lim_iff : c ≤ exc (V.lim X) (V.lim Y) ↔ ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in 𝒰, c ≤ (t i).exc θ (X i) (Y i) + ε := (V.depths_excess X Y).le_top_iff

theorem dist_le_iff : dist (V.lim X) (V.lim Y) ≤ c ↔ ∀ θ > 0, ∀ ε > 0, ∀ᶠ i in 𝒰, (t i).dist θ (X i) (Y i) ≤ c + ε :=
  (V.depths_dist X Y).top_le_iff

theorem le_dist_iff : c ≤ dist (V.lim X) (V.lim Y) ↔ ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in 𝒰, c ≤ (t i).dist θ (X i) (Y i) + ε :=
  (V.depths_dist X Y).le_top_iff

theorem lim_le_iff : V.lim X ≤ V.lim Y ↔ ∀ θ > 0, Tendsto (fun i => (t i).exc θ (X i) (Y i)) 𝒰 (𝓝 0) := by
  rw [← (V.depths_excess X Y).top_le_iff_tendsto (exc_nonneg ..), (exc_nonneg ..).ge_iff_eq', excess_eq_zero₂]

theorem lim_eq_iff : V.lim X = V.lim Y ↔ ∀ θ > 0, Tendsto (fun i => (t i).dist θ (X i) (Y i)) 𝒰 (𝓝 0) := by
  rw [← (V.depths_dist X Y).top_le_iff_tendsto dist_nonneg, dist_le_zero]

theorem rk_map_red_le_iff : rk ((red (V.lim X)).map f) ≤ c ↔ ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in 𝒰, t i θ f (X i) ≤ c + ε := (V.depths_test f X).bot_le_iff
theorem le_rk_map_red_iff : c ≤ rk ((red (V.lim X)).map f) ↔ ∀ θ > 0, ∀ ε > 0, ∀ᶠ i in 𝒰, c ≤ t i θ f (X i) + ε := (V.depths_test f X).le_bot_iff

theorem excess_red_lim_le_iff : exc (red (V.lim X)) (red (V.lim Y)) ≤ c ↔ ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in 𝒰, (t i).exc θ (X i) (Y i) ≤ c + ε :=
  (V.depths_excess X Y).bot_le_iff

theorem le_excess_red_lim_iff : c ≤ exc (red (V.lim X)) (red (V.lim Y)) ↔ ∀ θ > 0, ∀ ε > 0, ∀ᶠ i in 𝒰, c ≤ (t i).exc θ (X i) (Y i) + ε :=
  (V.depths_excess X Y).le_bot_iff

theorem dist_red_le_iff : dist (red (V.lim X)) (red (V.lim Y)) ≤ c ↔ ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in 𝒰, (t i).dist θ (X i) (Y i) ≤ c + ε :=
  (V.depths_dist X Y).bot_le_iff

theorem le_dist_red_iff : c ≤ dist (red (V.lim X)) (red (V.lim Y)) ↔ ∀ θ > 0, ∀ ε > 0, ∀ᶠ i in 𝒰, c ≤ (t i).dist θ (X i) (Y i) + ε :=
  (V.depths_dist X Y).le_bot_iff

theorem red_lim_le_iff : red (V.lim X) ≤ red (V.lim Y) ↔ ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in 𝒰, (t i).exc θ (X i) (Y i) ≤ ε := by
  rw [← excess_eq_zero₂, ← (exc_nonneg ..).ge_iff_eq', excess_red_lim_le_iff]; simp

theorem red_lim_eq_iff : red (V.lim X) = red (V.lim Y) ↔ ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in 𝒰, (t i).dist θ (X i) (Y i) ≤ ε := by
  rw [← dist_le_zero, dist_red_le_iff]; simp

theorem dist_lim_map_le (h : ∀ᶠ i in 𝒰, rk ((X i).map f) ≤ t i θ f (X i) + c) (p : 0 < θ := by positivity) :
    dist (V.lim fun i => (X i).map f) ((V.lim X).map f) ≤ c := by
  have := le_of_tendsto_of_tendsto (V.tendsto_rk _) ((V.tendsto_test_lim f X p).add_const c) h
  rw [dist_comm, dist_of_le (V.map_lim_le X f)]; linarith [(V.depths_test f X).le_top p]

theorem excess_ulim_le_add (h : ∀ᶠ i in 𝒰, exc (X i) (Y i) ≤ (t i).exc θ (X i) (Y i) + c) (p : 0 < θ := by positivity) :
    exc (ulim 𝒰 X) (ulim 𝒰 Y) - exc (V.lim X) (V.lim Y) ≤ c := by
  linarith [le_of_tendsto_of_tendsto (tendsto_exc_ultralimit 𝒰 X Y) ((V.tendsto_excMod X Y p).add_const c) h, (V.depths_excess X Y).le_top p]

theorem dist_lim_inf_le (h : ∀ᶠ i in 𝒰, exc (X i) (Y i) ≤ (t i).exc θ (X i) (Y i) + c) (p : 0 < θ := by positivity) :
    dist (V.lim fun i => X i ⊓ Y i) (V.lim X ⊓ V.lim Y) ≤ c := by
  rw [lim, ultralimit_inf]; exact (V.point.dist_inf ..).trans_le (V.excess_ulim_le_add h p)

theorem dist_lim_sup_le (h : ∀ᶠ i in 𝒰, exc (X i) (Y i) ≤ (t i).exc θ (X i) (Y i) + c) (p : 0 < θ := by positivity) :
    dist (V.lim fun i => X i ⊔ Y i) (V.lim X ⊔ V.lim Y) ≤ c := by
  rw [lim, ultralimit_sup]; exact (V.point.dist_sup ..).trans_le (V.excess_ulim_le_add h p)

theorem lim_map_iff : (V.lim fun i => (X i).map f) = (V.lim X).map f ↔ ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in 𝒰, rk ((X i).map f) ≤ t i θ f (X i) + ε := by
  refine ⟨fun e ε q => ?_, fun h => eq_of_forall_dist_le fun ε q => let ⟨_, p, h⟩ := h ε q; V.dist_lim_map_le h p⟩
  obtain ⟨θ, p, h⟩ := (((V.depths_test f X).sub (V.tendsto_rk fun i => (X i).map f)).le_top_iff (c := 0)).1 (by simp [e]) ε q
  exact ⟨θ, p, h.mono fun i h => by linarith⟩

theorem lim_inf_iff : (V.lim fun i => X i ⊓ Y i) = V.lim X ⊓ V.lim Y ↔
    ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in 𝒰, exc (X i) (Y i) ≤ (t i).exc θ (X i) (Y i) + ε := by
  refine ⟨fun e ε q => ?_, fun h => eq_of_forall_dist_le fun ε q => let ⟨_, p, h⟩ := h ε q; V.dist_lim_inf_le h p⟩
  have d := V.point.dist_inf (ulim 𝒰 X) (ulim 𝒰 Y)
  rw [← ultralimit_inf, point_ultralimit₂, point_ultralimit₂, point_ultralimit₂, e, dist_self] at d
  obtain ⟨θ, p, h⟩ := (((V.depths_excess X Y).sub (tendsto_exc_ultralimit 𝒰 X Y)).le_top_iff (c := 0)).1 (by linarith) ε q
  exact ⟨θ, p, h.mono fun i h => by linarith⟩

theorem lim_sup_iff_inf : (V.lim fun i => X i ⊔ Y i) = V.lim X ⊔ V.lim Y ↔ (V.lim fun i => X i ⊓ Y i) = V.lim X ⊓ V.lim Y := by
  simp only [lim, ultralimit_inf, ultralimit_sup]; exact V.point.map_inf_iff.symm

theorem lim_sup_iff : (V.lim fun i => X i ⊔ Y i) = V.lim X ⊔ V.lim Y ↔
    ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in 𝒰, exc (X i) (Y i) ≤ (t i).exc θ (X i) (Y i) + ε := V.lim_sup_iff_inf.trans V.lim_inf_iff

alias ⟨_, lim_map⟩ := lim_map_iff
alias ⟨_, lim_inf⟩ := lim_inf_iff
alias ⟨_, lim_sup⟩ := lim_sup_iff

theorem lim_map_of_rk (h : ∀ᶠ i in 𝒰, rk ((X i).map f) ≤ rk ((V.lim X).map f)) : (V.lim fun i => (X i).map f) = (V.lim X).map f :=
  (eq_of_le_of_rk_le (V.map_lim_le X f) (V.rk_lim_le h)).symm

theorem lim_sup_of_rk (h : ∀ᶠ i in 𝒰, rk (X i ⊔ Y i) ≤ rk (V.lim X ⊔ V.lim Y)) : (V.lim fun i => X i ⊔ Y i) = V.lim X ⊔ V.lim Y :=
  (eq_of_le_of_rk_le (V.sup_lim_le X Y) (V.rk_lim_le h)).symm

theorem lim_inf_of_rk (h : ∀ᶠ i in 𝒰, rk (V.lim X ⊓ V.lim Y) ≤ rk (X i ⊓ Y i)) : (V.lim fun i => X i ⊓ Y i) = V.lim X ⊓ V.lim Y :=
  eq_of_le_of_rk_le (V.lim_inf_le X Y) (V.le_rk_lim h)

theorem lim_sup_of_disjoint (h : Disjoint (V.lim X) (V.lim Y)) : (V.lim fun i => X i ⊔ Y i) = V.lim X ⊔ V.lim Y :=
  V.lim_sup_iff_inf.2 (V.lim_inf_of_rk (by simp [h.eq_bot]))

theorem lim_inf_of_codisjoint (h : Codisjoint (V.lim X) (V.lim Y)) : (V.lim fun i => X i ⊓ Y i) = V.lim X ⊓ V.lim Y :=
  V.lim_sup_iff_inf.1 (V.lim_sup_of_rk (by simp [h.eq_top, rk_le_card]))

variable (f X) in
theorem dist_lim_inf_ker : dist (V.lim fun i => X i ⊓ Lin.Sub.ker f) (V.lim X ⊓ Lin.Sub.ker f) =
    dist (V.lim fun i => (X i).map f) ((V.lim X).map f) := by
  have e := V.rk_lim_eq (X := X) (((V.tendsto_rk fun i => X i ⊓ Lin.Sub.ker f).add (V.tendsto_rk fun i => (X i).map f)).congr fun i => rk_exact ..)
  have l := V.lim_le_comap (X := fun i => X i ⊓ Lin.Sub.ker f) (Z := fun _ => ⊥) (.of_forall fun _ => inf_le_right)
  rw [lim_bot, ← Lin.Sub.ker] at l
  rw [dist_of_le (le_inf (V.lim_le_lim fun _ => inf_le_left) l), dist_comm, dist_of_le (V.map_lim_le X f)]
  linarith [rk_exact f (V.lim X)]

theorem lim_inf_ker (h : ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in 𝒰, rk ((X i).map f) ≤ t i θ f (X i) + ε) :
    (V.lim fun i => X i ⊓ Lin.Sub.ker f) = V.lim X ⊓ Lin.Sub.ker f := by
  rw [← dist_eq_zero, dist_lim_inf_ker, V.lim_map h, dist_self]

theorem dist_lim_comap_le (h : ∀ᶠ i in 𝒰, rk (Lin.Sub.map f ⊤ ⊔ Z i) ≤ t i θ (f.comp .fst + .snd) ((⊤ : (F i).Sub ι).prod (Z i)) + c)
    (p : 0 < θ := by positivity) : dist (V.lim fun i => (Z i).comap f) ((V.lim Z).comap f) ≤ c := by
  have e (L : Lin) := map_prod_comp_add f (⊤ : L.Sub ι)
  have d := V.dist_lim_map_le (f := f.comp .fst + .snd) (X := fun i => (⊤ : (F i).Sub ι).prod (Z i)) (by simpa only [e] using h) p
  rw [dist_comm, dist_of_le (V.map_lim_le ..), lim_prod, lim_top, e, rk_lim] at d
  simp only [e, ultralimit_sup, ultralimit_map₂, ultralimit_top₂] at d
  rw [dist_of_le (V.lim_comap_le Z f), rk_lim, ultralimit_comap, rk_comap, rk_comap, exc, exc, rk_lim]
  linarith

theorem lim_comap (h : ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in 𝒰, rk (Lin.Sub.map f ⊤ ⊔ Z i) ≤ t i θ (f.comp .fst + .snd) ((⊤ : (F i).Sub ι).prod (Z i)) + ε) :
    (V.lim fun i => (Z i).comap f) = (V.lim Z).comap f :=
  eq_of_forall_dist_le fun ε q => let ⟨_, p, h⟩ := h ε q; V.dist_lim_comap_le h p

theorem dist_lim_relImage_le {θ'} (h : ∀ᶠ i in 𝒰, exc ((X i).comap .fst) (R i) ≤ (t i).exc θ ((X i).comap .fst) (R i) + c)
    (k : ∀ᶠ i in 𝒰, rk ((R i).relImage (X i)) ≤ t i θ' .snd ((X i).comap .fst ⊓ R i) + c') (p : 0 < θ := by positivity)
    (q : 0 < θ' := by positivity) : dist (V.lim fun i => (R i).relImage (X i)) ((V.lim R).relImage (V.lim X)) ≤ c' + c := by
  have a := V.dist_lim_inf_le h p
  rw [lim_comap_fst] at a
  exact (dist_triangle ..).trans (add_le_add (V.dist_lim_map_le k q) ((dist_map_le ..).trans a))

theorem lim_relImage (h : ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in 𝒰, exc ((X i).comap .fst) (R i) ≤ (t i).exc θ ((X i).comap .fst) (R i) + ε)
    (k : ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in 𝒰, rk ((R i).relImage (X i)) ≤ t i θ .snd ((X i).comap .fst ⊓ R i) + ε) :
    (V.lim fun i => (R i).relImage (X i)) = (V.lim R).relImage (V.lim X) :=
  (V.lim_map k).trans (by rw [V.lim_inf h, lim_comap_fst]; rfl)

theorem lim_relImage_of_iso (l : ∀ᶠ i in 𝒰, X i ≤ (R i).map .fst) (a : (V.lim R).comap .inl = ⊥) (b : (V.lim R).comap .inr = ⊥) :
    (V.lim fun i => (R i).relImage (X i)) = (V.lim R).relImage (V.lim X) := by
  have e := (V.point.toPSpec ⊤).map_restrict (R := ulim 𝒰 R) (X := ulim 𝒰 X) trivial trivial (by simpa using ultralimit_mono₄ l) (by simp [point_ultralimit₂, b])
  simp only [Spec.toPSpec_apply] at e
  rw [lim, ultralimit_relImage, relImage, V.point.map_map_of_rk, e]; rfl
  rw [rk_map_eq (X := V.point _), V.point.rk_eq]; exact rk_map_le ..
  intro x m z
  have : x ∘ .inl ∈ (V.lim R).comap .inl := by
    rw [e, mem_inf, point_ultralimit₂, point_ultralimit₂] at m; rw [Lin.Sub.mem_comap]; convert m.2 using 1; ext (j | j); simp; simpa using (congrFun z j).symm
  rw [a, Lin.Sub.mem_bot] at this
  ext (j | j); exacts [congrFun this j, by simpa using congrFun z j]

end ValuedLimit
end RankTwoForms
