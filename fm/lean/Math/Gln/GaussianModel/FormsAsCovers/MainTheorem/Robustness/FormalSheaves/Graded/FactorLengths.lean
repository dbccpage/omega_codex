import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.SectionValueProducts

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule
open FormsAsCovers.Blur.True (Polarised IsScalar)
open Grand.Variety (ev od commute_evenEmbedding_oddEmbedding)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal

variable {Λ W ι κ Ω J : Type} [Ring Λ] [AddCommGroup W] [Module Λ W] [Fintype Ω] {G : Gauge Λ}

omit [Fintype Ω] in
theorem pi_sup_le (A B : Ω → Submodule Λ W) : Submodule.pi .univ (fun ω => A ω ⊔ B ω) ≤ .pi .univ A ⊔ .pi .univ B := fun ξ m => by
  choose a x b y e using fun ω => mem_sup.1 (m ω trivial)
  exact mem_sup.2 ⟨a, fun ω _ => x ω, b, fun ω _ => y ω, funext e⟩

variable (G) in
def defect [Fintype J] [LinearOrder J] (U N T : J → Submodule Λ (Ω → W)) (Z : Submodule Λ W) : ℝ≥0∞ :=
  let C (s : Set J) := Submodule.pi .univ (fun _ => Z) ⊔ ⨆ i ∈ s, U i
  ∑ j, (G (N j) (C (.Ioi j)) + G (U j) (T j ⊔ C (.Ioi j))) + G ⊤ (C .univ)

theorem defect_le [Fintype J] [LinearOrder J] {A B : J → Ω → Submodule Λ W} (U N T : J → Submodule Λ (Ω → W)) {Z Z' : Submodule Λ W} {ε : ℝ≥0∞}
    (after : ∀ j ω, B j ω ≤ Z ⊔ ⨆ i > j, A i ω) (all : ∀ ω, ⊤ ≤ Z ⊔ ⨆ i, A i ω) (near : Fintype.card Ω * G Z Z' + ∑ j, G (.pi .univ (A j)) (U j ⊔ .pi .univ (B j)) ≤ ε) :
    defect G U N T Z' ≤ ∑ j, (G (N j) (.pi .univ (B j)) + G (U j) (T j ⊔ .pi .univ (B j))) + (2 * Fintype.card J + 1) * ε := by
  have tail {s : Set J} (up : IsUpperSet s) {X : Ω → _} (l : ∀ ω, X ω ≤ Z ⊔ ⨆ i ∈ s, A i ω) : G (.pi .univ X) (.pi .univ (fun _ => Z') ⊔ ⨆ i ∈ s, U i) ≤ ε := by
    refine (G.mono_left (pi_le_tail l)).trans ((G.sup_left ..).trans_le (le_trans (add_le_add ((G.anti_right le_sup_left).trans (by simp)) ?_) near))
    exact (G.anti_right (sup_le_sup_left le_sup_right _)).trans ((tail_le G (.pi .univ <| A ·) U _ up).trans
      (Finset.sum_le_sum fun j _ => G.anti_right (sup_le_sup_left (pi_le_tail (after j)) _)))
  have each (j) := tail (isUpperSet_Ioi j) (after j)
  refine (add_le_add (Finset.sum_le_sum fun j _ => add_le_add ((G.triangle _ (.pi .univ (B j)) _).trans (add_le_add le_rfl (each j)))
    ((G.triangle _ (T j ⊔ .pi .univ (B j)) _).trans (add_le_add le_rfl ((G.sup_sup ..).trans (add_le_add (G.self _).le (each j))))))
      ((G.mono_left (pi_top _).ge).trans (tail isUpperSet_univ (by simpa using all)))).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring

section
variable {R : Type} [Sections R] (const : consts R →+* Module.End Λ W) (π : ℚ → ℚ → R → consts R)

abbrev evens (a b : ℚ) (s : R) : consts R := π a b (ev s)

def spread (𝔞 : Set (ℚ × R)) : ℚ → Submodule Λ W := prods const (fun a b s => π a b (od (od s))) 𝔞 ⊤

def images (w : ℚ) (u : κ → Ω → R) (Y : ℚ → Submodule Λ W) (t : ℚ) : Submodule Λ (Ω → W) := ⨆ k, (Y (t - w)).map (.pi fun ω => const (π (t - w) t (ev (u k ω))))

theorem length_modl_top (Z t) : (tensorSubquotient const π ⊤ Z).len G t = G (.map (const (π t t 1)) ⊤) (Z t) := by simp only [SubquotientModule₂.len, SubquotientModule₂.part, map_one, Pi.top_apply]

variable {const π} {Y : Space R} {A B : Ω → Set (ℚ × R)} {w t : ℚ} {𝓣 : Finset ℚ} {ε : ℝ≥0∞} {𝓡 : Graded ℚ R} {u : κ → Ω → R} {m : ℝ≥0} {Z : ℚ → Submodule Λ W}
  (h : Serves Y A B A w 𝓣 ε Λ 𝓡 u) (thick : (tensorSubquotient const π ⊤ ⊥).Thick 𝓡 G Y {0} m)
include h thick

theorem Serves.images_le (st : (tensorSubquotient const π ⊤ ⊥).Stable 𝓡 Z) : images const π w u Z t ≤ .pi .univ fun ω => prods const (evens π) (A ω) Z t :=
  iSup_le fun k => map_le_iff_le_comap.2 fun ξ x ω _ => h.inside k ω thick.1 st t ξ x

theorem Serves.near (mt : t ∈ 𝓣) :
    G (.pi .univ fun ω => prods const (evens π) (A ω) ⊤ t) (images const π w u ⊤ t ⊔ .pi .univ fun ω => prods const (evens π) (B ω) ⊤ t) ≤ m * ε :=
  h.onto (N := tensorSubquotient const π ⊤ ⊥) thick t mt

theorem Serves.cokernelLength_le_kleiman [Fintype κ] (st : (tensorSubquotient const π ⊤ ⊥).Stable 𝓡 Z) (mt : t ∈ 𝓣) :
    ∑ ω, cokernelLength₂ G const (evens π) (A ω) (prods const (evens π) (B ω) ⊤) Z t ≤ m * ε + Fintype.card κ * (tensorSubquotient const π ⊤ Z).len G (t - w) := by
  refine (G.pi ..).ge.trans ((G.triangle ..).trans (add_le_add (h.near thick mt) ((G.sup_le_add ..).trans
    ((add_le_of_nonpos_right (G.eq_zero (Submodule.pi_mono fun _ _ => le_sup_left)).le).trans ?_))))
  refine (G.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ ((tensorSubquotient const π ⊤ Z).len G (t - w)) fun k _ => ?_).trans (by simp))
  refine le_trans (G.mono ?_ (map_le_iff_le_comap.2 fun ξ m ω _ => mem_sup_right (h.inside k ω thick.1 st t ξ m))) (G.map_le (.pi fun ω => const (π (t - w) t (ev (u k ω)))) ..)
  exact map_le_iff_le_comap.2 fun ξ m => ⟨_, ⟨ξ, m, rfl⟩, funext fun ω => thick.1.act_one (by simpa using h.mem k ω) ξ⟩

theorem Serves.scalar_le {p : ℚ × R} (sub : ∀ ω, A ω ⊆ 𝓡.all ∧ B ω ⊆ 𝓡.all) (rep : IsRep 𝓡 (evens π)) (mp : p ∈ 𝓡.all) (c : ∀ s, Commute p.2 s) (mt : t - p.1 ∈ 𝓣) :
    G (images const π w u ⊤ t) (images const π w u (prods const (evens π) {p} ⊤) t ⊔ .pi .univ fun ω => prods const (evens π) (B ω) ⊤ t ⊔ Z t) ≤
      ∑ ω, cokernelLength₂ G const (evens π) (A ω) (prods const (evens π) (B ω) ⊤ ⊔ Z) (prods const (evens π) {p} ⊤) t + m * ε := by
  have comm {A} (a : A ⊆ 𝓡.all) := prods_comm (const := const) (Z := ⊤) rep (Set.singleton_subset_iff.2 mp) a fun _ e _ _ => e ▸ c _
  refine (G.mono_left (h.images_le thick SubquotientModule₂.stable_top)).trans ((G.triangle ..).trans (add_le_add (G.pi ..).le ((G.mono_left (pi_sup_le ..)).trans ((G.sup_le_add ..).trans
    ((add_le_of_nonpos_left (G.eq_zero le_sup_right).le).trans (le_trans (G.mono (fun ξ x => ?_) ?_)
      ((G.map_le ((const (π (t - p.1) t (ev p.2))).compLeft Ω) ..).trans (h.near thick mt))))))))
  · choose η x e using fun ω => ((congrFun (comm (sub ω).1) t).symm.trans prods_singleton).le (x ω trivial)
    exact ⟨η, fun ω _ => x ω, funext e⟩
  rw [Submodule.map_sup, images, Submodule.map_iSup]
  refine sup_le_sup (iSup_mono fun k => ?_) ?_
  · rintro _ ⟨_, ⟨ξ, -, rfl⟩, rfl⟩
    refine ⟨_, mem_prods (ξ := ξ) rfl (sub_right_comm ..) trivial, funext fun ω => ?_⟩
    have mu (t) := Graded.mem_sub (p := (w, u k ω)) (h.mem k ω) t
    exact (act_mul rep (mu t) (sub_right_comm t w p.1 ▸ Graded.mem_sub mp _) ξ).trans (c _ ▸ act_mul rep (Graded.mem_sub mp t) (mu _) ξ).symm
  · rintro _ ⟨ξ, x, rfl⟩ ω -
    exact mem_sup_left (prods_mono subset_rfl le_top t ((congrFun (comm (sub ω).2) t).le (mem_prods (φ := evens π) rfl rfl (x ω trivial))))

end

variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {ν : ℝ} {τ t : ℚ} {𝓡 : Graded ℚ X.Lim} {π : ℚ → ℚ → X.Lim → consts X.Lim}
  {const : consts X.Lim →+* Module.End Λ W} {𝔞 𝔟 : Set (ℚ × X.Lim)} {m : ℝ≥0} {Z : ℚ → Submodule Λ W} (h : IsModel X ν τ 𝓡 π) (full : HasConsts 𝓡)
include h full

theorem rep_evens : IsRep 𝓡 (evens π) := h.isRep.comp (Graded.maps_hom (𝓢 := 𝓡) (p := id) ev (full.move even))

theorem stable_spread (sub : 𝔞 ⊆ 𝓡.all) : (tensorSubquotient const π ⊤ ⊥).Stable 𝓡 (spread const π 𝔞) := fun a b s m =>
  show spread const π 𝔞 a ≤ (spread const π 𝔞 b).comap (const (π a b (ev s))) from prods_le.2 fun p k ξ _ => by
    have mp (t) : od (od p.2) ∈ 𝓡.sec (t - (t - p.1)) := full.move odd (full.move odd (Graded.mem_sub (sub k) t))
    have ms : ev s ∈ _ := full.move even m
    rw [mem_comap, act_mul h.isRep ms (mp a), commute_evenEmbedding_oddEmbedding, ← act_mul h.isRep (mp b) (by simpa)]
    exact mem_prods (φ := fun a b s => π a b (od (od s))) k rfl trivial

theorem stable_colon {p} (mp : p ∈ 𝓡.all) (c : ∀ s, Commute p.2 s) (st : (tensorSubquotient const π ⊤ ⊥).Stable 𝓡 Z) : (tensorSubquotient const π ⊤ ⊥).Stable 𝓡 (colon const (evens π) p Z) := fun a b s m ξ x => by
  have k (t) : p.2 ∈ 𝓡.sec (t + p.1 - t) := by rwa [add_sub_cancel_left]
  have m' : s ∈ 𝓡.sec (b + p.1 - (a + p.1)) := by simpa
  exact Set.mem_of_eq_of_mem (s := (Z (b + p.1) : Set W)) ((act_mul (rep_evens h full) (k b) m ξ).trans (c s ▸ (act_mul (rep_evens h full) m' (k a) ξ).symm)) (st m' _ x)

variable (l : .ofReal (ν / X.tower.v) * G (⊤ : Submodule Λ W) ⊥ ≤ m)
include l

theorem spread_le (a : 𝔞 ⊆ 𝓡.all) (b : 𝔟 ⊆ 𝓡.all) (t) :
    G (spread const π 𝔞 t) (spread const π 𝔟 t) ≤ m * X.geometry.G (idealInDegree X.geometry.toSpace 𝔞 t) (idealInDegree X.geometry.toSpace 𝔟 t) := by
  have e {𝔞} (a : 𝔞 ⊆ 𝓡.all) : spread const π 𝔞 t = (SubquotientModule₂.free (const.comp (moveConsts (lift (odd.trans odd)))) π).ideal 𝔞 ⊤ t :=
    biSup_congr fun p m => congrArg (fun c => Submodule.map (const c) ⊤) ((congrArg _ (moveHom_odd p.2).symm).trans (model_move h full _ (Graded.mem_sub (a m) t)))
  rw [e a, e b]; exact thick_ideal (N := .free _ π) (h.thick_free _ l) a b t

theorem len_spread (b : 𝔟 ⊆ 𝓡.all) (t) : (tensorSubquotient const π ⊤ (spread const π 𝔟)).len G t ≤ m * X.geometry.G (X.geometry.Γ t) (idealInDegree X.geometry.toSpace 𝔟 t) := by
  have := spread_le (const := const) (𝔞 := {(0, 1)}) h full l (Set.singleton_subset_iff.2 𝓡.one_mem) b t
  rw [spread, prods_singleton, idealInDegree, iSup_singleton] at this
  simpa only [SubquotientModule₂.len, SubquotientModule₂.part, sub_zero, map_one, Rat.cast_zero, Space.im, Space.times_one] using this

theorem len_narrow {a e : ℚ} {s N : X.Lim} (ms : s ∈ 𝓡.sec a) (mN : N ∈ 𝓡.sec e) (t) : (tensorSubquotient const π ⊤ (Z ⊔ spread const π {(a + e, s * N)})).len G t ≤
    (tensorSubquotient const π ⊤ (Z ⊔ spread const π {(a, s)})).len G t + m * X.geometry.G (X.geometry.Γ (t - a : ℚ)) (X.geometry.im N ((t - a : ℚ) - e)) := by
  rw [length_modl_top, length_modl_top, Pi.sup_apply, Pi.sup_apply]
  refine (G.triangle ..).trans (add_le_add le_rfl ((G.sup_sup ..).trans ((add_le_of_nonpos_left (G.self _).le).trans
    ((spread_le h full l (Set.singleton_subset_iff.2 ms) (Set.singleton_subset_iff.2 (𝓡.mul_mem ms mN)) t).trans (mul_le_mul_right ?_ _)))))
  simp only [idealInDegree, iSup_singleton, Rat.cast_add, Rat.cast_sub, sub_sub, Space.im, Space.times_mul]
  exact X.geometry.G.map_le ..

end FormsAsCovers.Blur.ModuleRanks.Layer
