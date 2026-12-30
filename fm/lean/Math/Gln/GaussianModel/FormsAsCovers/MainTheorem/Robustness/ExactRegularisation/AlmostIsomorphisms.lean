import Gln.GaussianModel.QuaternionForms.Length.Gauge
import Mathlib.Algebra.Exact.Basic
import Mathlib.Tactic

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open QuaternionForms Submodule
open LinearMap (piMap proj)
open scoped ENNReal

variable {Λ ι : Type} [Ring Λ] (G : Gauge Λ) {U V W : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module Λ (U i)] [∀ i, AddCommGroup (V i)] [∀ i, Module Λ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module Λ (W i)] {A A' : Submodule Λ (∀ i, U i)} {S : Submodule Λ (∀ i, V i)} {T : Submodule Λ (∀ i, W i)} {f f' : ∀ i, U i →ₗ[Λ] V i}
  {g : ∀ i, V i →ₗ[Λ] W i} {i : ι}

def projectionDefect (i : ι) (S : Submodule Λ (∀ i, V i)) : ℝ≥0∞ := G ⊤ (S.map (proj i)) + G (S ⊓ (proj i).ker) ⊥

def mapsToDefect (g : ∀ i, V i →ₗ[Λ] W i) (S : Submodule Λ (∀ i, V i)) (T : Submodule Λ (∀ i, W i)) : ℝ≥0∞ := G (S.map (piMap g)) T

def off {M N : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] (f : M →ₗ[Λ] N) : ℝ≥0∞ := G f.ker ⊥ + G ⊤ f.range

theorem mapsToDefect_eq_comap : mapsToDefect G f A S = G A (S.comap (piMap f)) := G.map_left ..
theorem mapsToDefect_eq_zero (h : ∀ v ∈ A, piMap f v ∈ S) : mapsToDefect G f A S = 0 := G.eq_zero (map_le_iff_le_comap.2 h)
theorem mapDefect_map : mapsToDefect G g (A.map (piMap f)) T = mapsToDefect G (fun i => g i ∘ₗ f i) A T := by rw [mapsToDefect, ← map_comp]; rfl
theorem mapDefect_comap : mapsToDefect G f A (T.comap (piMap g)) = mapsToDefect G (fun i => g i ∘ₗ f i) A T := by rw [mapsToDefect_eq_comap, mapsToDefect_eq_comap]; rfl
theorem mapDefect_sup_le : mapsToDefect G f (A ⊔ A') S ≤ mapsToDefect G f A S + mapsToDefect G f A' S := by simpa only [mapsToDefect_eq_comap] using G.sup_le_add ..
theorem mapDefect_iSup_le {α : Type} [Fintype α] {A : α → Submodule Λ (∀ i, U i)} : mapsToDefect G f (⨆ k, A k) S ≤ ∑ k, mapsToDefect G f (A k) S := by simpa only [mapsToDefect_eq_comap] using G.iSup_le_sum ..

variable (S) in
theorem mapsToDefect_comp_le : mapsToDefect G (fun i => g i ∘ₗ f i) A T ≤ mapsToDefect G f A S + mapsToDefect G g S T := 
  (mapDefect_map G).ge.trans ((G.triangle _ (S.map (piMap g)) _).trans (add_le_add (G.map_le ..) le_rfl))

theorem mapDefect_le_of_map_le (h : S.map (piMap g) ≤ T) {k : ∀ i, U i →ₗ[Λ] W i} (e : ∀ i, k i = g i ∘ₗ f i) : mapsToDefect G k A T ≤ mapsToDefect G f A S := by
  simpa [← e, show mapsToDefect G g S T = 0 from G.eq_zero h] using mapsToDefect_comp_le G S (f := f) (g := g) (A := A) (T := T)

theorem mapsToDefect_add_le : mapsToDefect G (f + f') A S ≤ mapsToDefect G f A S + mapsToDefect G f' A S :=
  (G.sup_le_add (A.map (piMap f)) (A.map (piMap f')) S).trans' (G.mono_left (map_le_iff_le_comap.2 fun _ m => add_mem_sup (mem_map_of_mem (f := piMap f) m) (mem_map_of_mem (f := piMap f') m)))

theorem mapDefect_neg : mapsToDefect G (-f) A S = mapsToDefect G f A S := congrArg (G · S) (Submodule.map_neg A (piMap f))

theorem mapDefect_sum_le {α : Type} (s : Finset α) (f : α → ∀ i, U i →ₗ[Λ] V i) : mapsToDefect G (∑ k ∈ s, f k) A S ≤ ∑ k ∈ s, mapsToDefect G (f k) A S :=
  s.le_sum_of_subadditive (mapsToDefect G · A S) (mapsToDefect_eq_zero G fun _ _ => S.zero_mem).le (fun _ _ => mapsToDefect_add_le G) f

theorem map_proj : (A.map (piMap f)).map (proj i) = (A.map (proj i)).map (f i) := by rw [← map_comp, ← map_comp]; rfl

theorem gauge_le_map {M N : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] (p : M →ₗ[Λ] N) {X Y Z} (x : X ≤ Z) (y : Y ≤ Z) :
    G X Y ≤ G (map p X) (map p Y) + G (Z ⊓ p.ker) ⊥ := by
  rw [G.map_map]
  refine (G.anti_right (inf_le_right (a := Y ⊔ p.ker))).trans ((G.inf_right ..).trans_le (add_le_add le_rfl ?_))
  grw [x, inf_comm, sup_inf_assoc_of_le _ y, G.self_sup, inf_comm]; exact G.anti_right bot_le

theorem projectionDefect_map_le : projectionDefect G i (A.map (piMap f)) ≤ projectionDefect G i A + off G (f i) := by
  rw [projectionDefect, projectionDefect, off, map_proj, map_inf_eq_map_inf_comap, G.map_bot]
  have a := gauge_le_map G (proj i) (inf_le_left (a := A) (b := (f i).ker.comap (proj i))) bot_le
  grw [Submodule.map_bot, ← map_inf_eq_map_inf_comap, inf_le_right (b := (f i).ker)] at a
  exact (add_le_add (G.top_map_le ..) ((G.anti_right bot_le).trans a)).trans_eq (by ring)

theorem projectionDefect_comap_le [Fintype ι] : projectionDefect G i (S.comap (piMap f)) ≤ projectionDefect G i S + 2 * ∑ k, off G (f k) := by
  have ker : G (piMap f).ker ⊥ = ∑ k, G (f k).ker ⊥ := by rw [← G.pi, pi_univ_bot]; congr 1; ext; simp [funext_iff]
  have coker : G ⊤ (piMap f).range ≤ ∑ k, G ⊤ (f k).range := by
    rw [← G.pi, pi_top]; exact G.anti_right fun v m => ⟨fun k => (m k trivial).choose, funext fun k => (m k trivial).choose_spec⟩
  have a := gauge_le_map G (f i) (le_top (a := ⊤)) (le_top (a := (S.comap (piMap f)).map (proj i)))
  grw [top_inf_eq, ← map_proj, G.triangle (map (f i) ⊤) (S.map (proj i)), G.map_le (proj i) S, map_comap_eq, G.inf_self, G.mono_left (le_top (a := S)), coker, le_top (a := map (f i) ⊤)] at a
  have b := gauge_le_map G (piMap f) (le_top (a := S.comap (piMap f) ⊓ (proj i).ker)) (le_top (a := ⊥))
  grw [top_inf_eq, ker, Submodule.map_bot, show map (piMap f) (S.comap (piMap f) ⊓ (proj i).ker) ≤ S ⊓ (proj i).ker from map_le_iff_le_comap.2 fun v => by simp +contextual] at b
  grw [projectionDefect, a, b, Finset.single_le_sum (f := fun k => G (f k).ker ⊥) (by simp) (Finset.mem_univ i)]
  exact le_iff_exists_add.2 ⟨∑ k, G ⊤ (f k).range, by simp only [projectionDefect, off, Finset.sum_add_distrib]; ring⟩

variable (T) in
theorem isoDefect_comap_le (inj : ∀ i, Function.Injective (f i)) (e : ∀ i, Function.Exact (f i) (g i)) : projectionDefect G i (S.comap (piMap f)) ≤ projectionDefect G i S + (mapsToDefect G g S T + projectionDefect G i T) := by
  rw [projectionDefect, projectionDefect, add_right_comm, ← G.map_eq (inj i), ← G.map_eq (f := piMap f) (.piMap inj), Submodule.map_bot, ← map_proj, map_comap_eq]
  refine add_le_add ?_ (G.mono_left (map_le_iff_le_comap.2 fun v => by simp +contextual))
  refine (G.triangle _ (S.map (proj i) ⊓ map (f i) ⊤) _).trans (add_le_add ((G.inf_self ..).trans_le (G.mono_left le_top)) ?_)
  rw [map_inf_eq_map_inf_comap]
  refine (G.map_le ..).trans ((G.inf_le_add ..).trans ?_)
  rw [G.eq_zero (inf_le_left (a := S)), add_zero]
  refine (G.anti_right (Y' := (piMap g).ker) fun v m => ?_).trans ?_
  · choose u h using fun k => (e k _).1 (congrFun m k); exact ⟨u, funext h⟩
  rw [← G.map_bot]
  refine (G.mono_left (X' := S.map (piMap g) ⊓ (proj i).ker) (by exact map_le_iff_le_comap.2 fun v m => ⟨mem_map_of_mem m.1, (e i _).2 (m.2.imp fun _ => And.right)⟩)).trans ?_
  exact (G.triangle _ (T ⊓ (proj i).ker) _).trans (add_le_add ((G.inf_inf ..).trans (by simp [mapsToDefect])) le_add_self)

variable (A) in
theorem isoDefect_map_le (onto : Function.Surjective (g i)) (e : ∀ i, Function.Exact (f i) (g i)) : projectionDefect G i (S.map (piMap g)) ≤ projectionDefect G i S + (mapsToDefect G f A S + projectionDefect G i A) := by
  rw [projectionDefect, projectionDefect, map_proj, map_inf_eq_map_inf_comap, G.map_bot, add_assoc]
  refine add_le_add (by simpa [LinearMap.range_eq_top.2 onto] using G.top_map_le (g i) (S.map (proj i))) ?_
  refine (G.anti_right (Y' := A.map (piMap f) ⊓ S) (by exact inf_le_left.trans (map_le_iff_le_comap.2 fun v _ => funext fun k => (e k).apply_apply_eq_zero _))).trans
    ((gauge_le_map G (proj i) inf_le_left inf_le_right).trans ?_)
  rw [add_comm, add_comm (mapsToDefect ..)]
  refine add_le_add le_rfl ((G.triangle ..).trans (add_le_add (le_add_right ?_) ((G.map_le (proj i) (A.map (piMap f)) _).trans (G.self_inf ..).le)))
  rw [map_proj]
  exact (G.map_le (f i) ⊤ _).trans' (G.mono_left (map_le_iff_le_comap.2 fun v m => ((e i _).1 m.2).imp fun _ h => ⟨trivial, h⟩))

theorem projectionDefect_sup_le {q : ∀ i, U i →ₗ[Λ] W i} (onto : ∀ w, ∃ u v, q i u + g i v = w) (inj : ∀ u v, q i u + g i v = 0 → u = 0 ∧ v = 0) :
    projectionDefect G i (A.map (piMap q) ⊔ S.map (piMap g)) ≤ projectionDefect G i A + projectionDefect G i S := by
  rw [projectionDefect, projectionDefect, projectionDefect, add_add_add_comm, Submodule.map_sup, map_proj, map_proj]
  refine add_le_add (.trans (G.mono_left fun w _ => ?_) ((G.sup_sup ..).trans (add_le_add (G.map_le (q i) ..) (G.map_le (g i) ..))))
    (.trans (G.mono ?_ (by simp)) ((G.sup_sup ..).trans (add_le_add (G.map_le (piMap q) ..) (G.map_le (piMap g) ..))))
  · obtain ⟨u, v, rfl⟩ := onto w; exact add_mem_sup (mem_map_of_mem trivial) (mem_map_of_mem trivial)
  rintro _ ⟨m, z⟩
  obtain ⟨_, ⟨u, a, rfl⟩, _, ⟨v, b, rfl⟩, rfl⟩ := mem_sup.1 m
  exact add_mem_sup (mem_map_of_mem ⟨a, (inj _ _ z).1⟩) (mem_map_of_mem ⟨b, (inj _ _ z).2⟩)

def times (n : ℕ) (S : Submodule Λ (∀ i, V i)) : Submodule Λ (∀ i, Fin n → V i) := ⨆ k, S.map (piMap fun i => .single Λ (fun _ => V i) k)

theorem isoDefect_times_le (n) : projectionDefect G i (times n S) ≤ n * projectionDefect G i S := by
  let e : (Fin n → ∀ i, V i) →ₗ[Λ] ∀ i, Fin n → V i := .pi fun i => (proj i).compLeft _
  have k : times n S = (pi .univ fun _ => S).map e := by
    simp only [← iSup_map_single, Submodule.map_iSup, ← map_comp]
    exact iSup_congr fun k => congrArg S.map (LinearMap.ext fun v => funext₂ fun i l => by by_cases h : l = k <;> simp [e, h])
  have sum {M : Type} [AddCommGroup M] [Module Λ M] (X Y : Submodule Λ M) : n * G X Y = G (pi .univ fun _ : Fin n => X) (pi .univ fun _ => Y) := by simp
  rw [projectionDefect, projectionDefect, mul_add, sum, sum, k, pi_top, pi_univ_bot]
  refine add_le_add (G.anti_right fun v m => ?_) (.trans (G.mono ?_ (by simp)) (G.map_le e ..))
  · choose u m h using fun k => m k trivial
    exact ⟨_, ⟨u, fun k _ => m k, rfl⟩, funext h⟩
  · rintro _ ⟨⟨u, m, rfl⟩, z⟩; exact ⟨u, fun k h => ⟨m k h, congrFun z k⟩, rfl⟩

theorem mapDefect_times_le (n) : mapsToDefect G (fun i => (f i).compLeft (Fin n)) (times n A) (times n S) ≤ n * mapsToDefect G f A S := by
  refine (mapDefect_iSup_le G).trans ((Finset.sum_le_card_nsmul _ _ (mapsToDefect G f A S) fun k _ => ?_).trans (by simp))
  exact (mapDefect_map G).trans_le (mapDefect_le_of_map_le G (le_iSup_of_le k le_rfl) fun i => LinearMap.ext fun v => funext fun l => by by_cases h : l = k <;> simp [h])

theorem mapDefect_matrix_le {m n} {x : Fin n → Fin m → ∀ i, U i →ₗ[Λ] V i} {c} (h : ∀ j k, mapsToDefect G (x j k) A S ≤ c) :
    mapsToDefect G (fun i => .pi fun j => ∑ k, x j k i ∘ₗ proj k) (times m A) (times n S) ≤ m * (n * c) := by
  refine (mapDefect_iSup_le G).trans ((Finset.sum_le_card_nsmul _ _ (n * c) fun k _ => ?_).trans (by simp))
  refine (mapDefect_map G).trans_le (le_of_eq_of_le (congrArg (mapsToDefect G · _ _) ?_) ((mapDefect_sum_le G .univ fun j i => .single Λ (fun _ => V i) j ∘ₗ x j k i).trans
    ((Finset.sum_le_card_nsmul .univ _ c fun j : Fin n => by exact fun _ => (mapDefect_le_of_map_le G (le_iSup_of_le j le_rfl) fun _ => rfl).trans (h j k)).trans (by simp))))
  exact funext fun i => LinearMap.ext fun v => funext fun j => by simp [Pi.single_apply, apply_ite (x _ _ _)]

end FormsAsCovers.Summit.Robustness.Exact
