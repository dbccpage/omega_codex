import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.SpanLengths

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e g : Point} {W : Stage F} {a δ : ι → Deg H}
  {κ : Type} [Fintype κ] {N A : W.Sub}

theorem Frame.Null.add' {f f' : ι → ℝ} (h : F.Null f) (k : F.Null f') : F.Null (f + f') := by simpa using! h.add k

theorem Frame.null_sum {f : κ → ι → ℝ} (h : ∀ k, F.Null (f k)) : F.Null fun n => ∑ k, f k n := by simpa using tendsto_finsetSum .univ fun k _ => h k

namespace Stage

theorem null_of_le {f f' : ι → ℝ} (h : F.Null fun n => f' n / W.unit n) (l : ∀ n, f n ≤ f' n) (z : ∀ n, 0 ≤ f n := by intro; apply relLength_nonneg) :
    F.Null fun n => f n / W.unit n := squeeze_zero (fun n => div_nonneg (z n) (W.pos n).le) (fun n => div_le_div_of_nonneg_right (l n) (W.pos n).le) h

theorem null_add {f f' : ι → ℝ} (h : F.Null fun n => f n / W.unit n) (k : F.Null fun n => f' n / W.unit n) : F.Null fun n => (f n + f' n) / W.unit n := by
  simpa [add_div] using h.add k

theorem null_sum {f : κ → ι → ℝ} (h : ∀ k, F.Null fun n => f k n / W.unit n) : F.Null fun n => (∑ k, f k n) / W.unit n := by
  simpa only [Finset.sum_div] using Frame.null_sum h

variable (x : κ → W.Central δ)

def glue (n a b) : (κ → (W.M n).obj a) →ₗ[(W.Y n).Cᵐᵒᵖ] (W.M n).obj b := ∑ k, ((x k).u n).app a b ∘ₗ .proj (φ := fun _ => (W.M n).obj a) k

theorem glue_apply (n a b v) : glue x n a b v = ∑ k, ((x k).u n).app a b (v k) := by simp [glue]

theorem glue_comm {n s a b a' b'} (u : Shifted (W.M n) s) (h : a + s = a') (k : b + s = b') (v) :
    u.app b b' (glue x n a b v) = glue x n a' b' (u.app a a' <| v ·) := by
  simp only [glue_apply, map_sum]; exact Finset.sum_congr rfl fun _ _ => u.comm h k ..

theorem map_glue (n a b V) : Submodule.map (glue x n a b) (.pi .univ fun _ => V) = ⨆ k, Submodule.map (((x k).u n).app a b) V := by
  classical
  simp only [← Submodule.iSup_map_single, Submodule.map_iSup, ← Submodule.map_comp]
  congr! with k; ext v
  rw [LinearMap.comp_apply, glue_apply, Finset.sum_eq_single k] <;> simp +contextual

def Onto (a : ι → Deg H) (N : W.Sub) : Prop := F.Null (term (a + δ) N (⨆ k, (x k).push N))

def Into (a : ι → Deg H) (A : W.Sub) : Prop :=
  F.Null fun n => xs (((A n).1 _).comap (glue x n (a n) (a n + δ n))) (.pi .univ fun _ => (A n).1 _) / W.unit n

omit [Fintype κ] in
theorem Sub.iSup_apply (N : κ → W.Sub) (n a) : ((⨆ k, N k) n).1 a = ⨆ k, (N k n).1 a := by simp

theorem row_push {n a b} (h : a + δ n = b) (N : W.Sub) : ((⨆ k, (x k).push N) n).1 b = .map (glue x n a b) (.pi .univ fun _ => (N n).1 a) := by
  rw [map_glue, Sub.iSup_apply]; exact iSup_congr fun _ => Shifted.map_apply _ h _

variable {x}

theorem onto_iff {b : ι → Deg H} (h : ∀ n, a n + δ n = b n) :
    Onto x a N ↔ F.Null fun n => xs ((N n).1 (b n)) (.map (glue x n (a n) (b n)) (.pi .univ fun _ => (N n).1 _)) / W.unit n := by
  cases funext h; simp only [← row_push x rfl]; rfl

theorem Into.out {b : ι → Deg H} (k : Into x a A) (h : ∀ n, a n + δ n = b n) :
    F.Null fun n => xs (((A n).1 _).comap (glue x n (a n) (b n))) (.pi .univ fun _ => (A n).1 _) / W.unit n := by cases funext h; exact k

theorem Into.ker (k : Into x a ⊥) : F.Null fun n => xs (glue x n (a n) (a n + δ n)).ker ⊥ / W.unit n := by simpa [Into] using k

theorem index_glue (x : κ → W.Central δ) (a) (N : W.Sub) (n) : term (a + δ) N ⊥ n - Fintype.card κ * term a N ⊥ n =
    term (a + δ) N (⨆ k, (x k).push N) n - xs ((.pi .univ fun _ => (N n).1 _) ⊓ (glue x n (a n) (a n + δ n)).ker) ⊥ / W.unit n := by
  have l : ⨆ k, (x k).push N ≤ N := iSup_le fun _ n _ => Submodule.map_le_iff_le_comap.2 ((N n).2 ..)
  have e := relLength_pi₂ (fun _ : κ => (N n).1 (a n)) fun _ => ⊥
  simp only [term_eq, ← mul_div_assoc, ← sub_div]; congr 1
  rw [relLength_of_le₂ (l n _), row_push x (b := (a + δ) n) rfl, relLength_map_left, relLength_eq_sub_inf _ (.comap _ _)]
  simp only [Submodule.pi_univ_bot, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
  rw [e]; exact (sub_sub_sub_cancel_right ..).symm.trans (sub_right_comm ..)

theorem into_bot (h : Onto x a ⊤) (k : F.Null fun n => term (a + δ) (⊤ : W.Sub) ⊥ n - Fintype.card κ * term a (⊤ : W.Sub) ⊥ n) : Into x a ⊥ := by
  have := h.sub k
  simp only [index_glue x, sub_sub_cancel] at this; simpa [Into] using this

namespace Onto

theorem tendsto (h : Onto x a N) (k : Into x a ⊥) : F.Null fun n => term (a + δ) N ⊥ n - Fintype.card κ * term a N ⊥ n := by
  simp only [index_glue x]; simpa only [sub_zero] using h.sub (null_of_le k.ker fun n => relLength_mono₂ (inf_le_right (a := .pi .univ fun _ => (N n).1 _)) le_rfl)

theorem into (h : Onto x a A) (k : Into x a ⊥) : Into x a A := null_of_le (null_add ((onto_iff fun _ => rfl).1 h) k.ker) fun n =>
  (relLength_triangle₂ ..).trans (add_le_add (relLength_comap_le₂ ..) (by rw [Submodule.comap_map_eq, sup_comm, relLength_sup_self]; exact relLength_mono₂ le_rfl bot_le))

theorem bot : Onto x a ⊥ := tendsto_const_nhds.congr fun _ => by simp [term]

theorem sup (h : Onto x a N) (k : Onto x a A) : Onto x a (N ⊔ A) := by
  rw [onto_iff fun _ => rfl] at *
  exact null_of_le (null_add h k) fun n => (relLength_sup_le₂ ..).trans (add_le_add (relLength_mono₂ le_rfl (Submodule.map_mono (Submodule.pi_mono fun _ _ => le_sup_left)))
    (relLength_mono₂ le_rfl (Submodule.map_mono (Submodule.pi_mono fun _ _ => le_sup_right))))

theorem inf (h : Onto x a N) (k : Into x a A) : Onto x a (N ⊓ A) := by
  rw [onto_iff fun _ => rfl] at *
  refine null_of_le (null_add h k) fun n => le_trans (relLength_mono₂ le_rfl (Submodule.map_mono ?_)) (relLength_map_inf_comap_le (f := .id) (f' := .id) (z := glue x n _ _) (z' := glue x n _ _) rfl ..)
  exact fun _ m j u => ⟨m.1 j u, m.2 j u⟩

theorem push (h : Onto x a N) (u : W.Endo e) : Onto x (a + u.shift) (u.push N) := by
  refine (onto_iff (b := fun n => a n + δ n + u.shift n) fun _ => add_right_comm ..).2 (null_of_le ((onto_iff fun _ => rfl).1 h) fun n => ?_)
  simp only [Endo.push, Pi.add_apply, Shifted.map_apply _ rfl]
  refine (relLength_mono₂ le_rfl ?_).trans (relLength_map_le₂ ..)
  rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
  exact ⟨_, fun j k => ⟨_, m j k, rfl⟩, (glue_comm x _ rfl rfl v).symm⟩

theorem pull (h : Onto x a ⊤) {u : W.Endo e} (k : Into x (a + u.shift) A) : Onto x a (u.pull A) := by
  rw [onto_iff fun _ => rfl] at *
  exact null_of_le (null_add h (k.out (b := fun n => a n + δ n + u.shift n) fun _ => add_right_comm ..)) fun n =>
    (relLength_mono₂ (le_inf le_top le_rfl) (Submodule.map_mono (by exact fun _ m => m.2))).trans
      (relLength_map_inf_comap_le (f := ((u.u n).app _ _).compLeft κ) (f' := (u.u n).app _ _) (LinearMap.ext (glue_comm x _ rfl rfl)) ..)

theorem solve {α β : Type} [Fintype α] [Fintype β] {s : ∀ n, System α β (W.M n)} {N : α → W.Sub} {A : β → W.Sub} {i₀} (z : ∀ n, (s n).a i₀ = 0)
    (h : ∀ i, Onto x (fun n => a n + (s n).a i) (N i)) (k : ∀ j, Into x (fun n => a n + (s n).b j) (A j)) : Onto x a fun n => (s n).solve (N · n) (A · n) i₀ := by
  refine (onto_iff fun _ => rfl).2 (null_of_le (null_add (null_sum fun i => (onto_iff fun _ => add_right_comm ..).1 (h i))
    (null_sum fun j => (k j).out fun _ => add_right_comm ..)) fun n => ?_)
  let f (b) : (∀ i, (W.M n).obj (b + (s n).a i)) →ₗ[(W.Y n).Cᵐᵒᵖ] ∀ j, (W.M n).obj (b + (s n).b j) :=
    .pi fun j => ∑ i, ((s n).u j i).app _ _ ∘ₗ .proj (φ := fun i => (W.M n).obj (b + (s n).a i)) i
  let f' : (∀ i, κ → (W.M n).obj (a n + (s n).a i)) →ₗ[(W.Y n).Cᵐᵒᵖ] ∀ j, κ → (W.M n).obj (a n + (s n).b j) :=
    ⟨⟨fun w j l => f _ (w · l) j, fun _ _ => funext₂ fun j _ => congrFun (map_add (f _) ..) j⟩, fun _ _ => funext₂ fun j _ => congrFun (map_smul (f _) ..) j⟩
  have e (b w j) : f b w j = ∑ i, ((s n).u j i).app _ _ (w i) := by simp [f]
  rw [← relLength_pi₂, ← relLength_pi₂]
  refine le_trans ?_ ((relLength_map_inf_comap_le (f := f') (f' := f (a n + δ n)) (z := .piMap fun _ => glue x n _ _) (z' := .piMap fun _ => glue x n _ _) ?_
    (.pi .univ fun i => .pi .univ fun _ => (N i n).1 _) _ _ (.pi .univ fun j => (A j n).1 _)).trans (add_le_add (relLength_mono₂ le_rfl ?_) (relLength_mono₂ (fun _ m => m) le_rfl)))
  · refine (relLength_mono₂ (Submodule.map_mono ?_) ?_).trans (relLength_map_le₂ ..)
    · exact fun w m => ⟨fun i _ => m.1 i, fun j _ => (e _ w j ▸ m.2 j :)⟩
    rintro _ ⟨_, ⟨w, m, rfl⟩, rfl⟩
    exact ⟨_, fun l _ => ⟨(w · l), ⟨fun i => m.1 i trivial l trivial, fun j => e _ (w · l) j ▸ m.2 j trivial l trivial⟩, rfl⟩,
      (glue_comm x (.central _ 0 1) (by simp [z]) (by simp [z]) _).symm⟩
  · refine LinearMap.ext fun w => funext fun j => (e ..).trans ((Finset.sum_congr rfl fun i _ =>
      glue_comm x _ (a' := a n + (s n).b j) (by abel) (by abel) _).trans ((map_sum ..).symm.trans (congrArg _ (funext fun l => ?_))))
    exact (Finset.sum_apply ..).trans (e ..).symm
  · intro v m
    choose w h k using fun i => m i trivial
    exact ⟨w, fun i _ => h i, funext k⟩

end Onto

end Stage

end FormsAsCovers.Summit.Products.Lat
