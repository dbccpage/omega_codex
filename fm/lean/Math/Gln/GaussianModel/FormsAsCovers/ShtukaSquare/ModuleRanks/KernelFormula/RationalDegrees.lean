import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.RationalGenerators

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Square
open Layer (deg gens)
open scoped ENNReal
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 ℒ : Type} [Group 𝔎] [Preorder ℒ] [OrderBot ℒ] (S : Square L n) (𝓒 : Cells n 𝔎 ℒ)
  {U U' : Set (Label n)} {l l' : ℒ} {C : ℝ}

def basis (U : Set (Label n)) : Set ((ℚ × ℚ) × S.R) := (Layer.exists_dense (rels_subset (A := U)) (S.eqs S.graded U)).choose

def part (l : ℒ) (Z : Finset (Fin (𝓒.index l))) : Set (Label n) := ⋃ i ∈ Z, 𝓒.coset l i

abbrev power (k : ℚ) : (ℚ × ℚ) × S.R := ((k, k), S.theta (k, k))

structure Swaps (U : Set (Label n)) (t : ℚ) (p q : (ℚ × ℚ) × S.R) : Prop where
  left : S.IsDenom (deg p.1) p.2
  right : S.IsDenom (deg q.1) q.2
  zero {T : ℚ} : p.1.2 < T → S.space₂.excess {(deg p.1, p.2)} ({(deg q.1, q.2)} ∪ S.rels U) (deg (t, T)) = 0

variable {S 𝓒}

theorem basis_subset : basis S U ⊆ S.eqs S.graded U := (Layer.exists_dense rels_subset _).choose_spec.1

theorem basis_countable : (basis S U).Countable := (Layer.exists_dense rels_subset _).choose_spec.2.1

theorem gens_basis : gens (basis S U) ⊆ S.rels U := Set.image_subset_iff.2 fun _ m => basis_subset m

theorem basis_spans (h : Layer.Spans S (S.rels U)) (D) : S.space₂.excess (S.rels U) (gens (basis S U)) (deg D) = 0 :=
  (Layer.exists_dense rels_subset _).choose_spec.2.2 D <| S.G.zero_trans (h.zero _) <| S.G.eq_zero <| S.space₂.ideal_mono <| Set.image_mono fun _ m =>
    ⟨Layer.mult_subset rels_subset m, let ⟨_, k, _, s, e⟩ := m.2; e ▸ k.2.mul_right (S.poly_mem s)⟩

theorem theta_add (D D') : S.theta (D + D') = S.theta D * S.theta D' := by
  simp only [Square.theta, Prod.fst_add, Prod.snd_add, S.Θ.map_add_eq_mul, map_mul]
  exact Commute.mul_mul_mul_comm (by simpa [Square.theta] using theta_comm (S := S) (D'.1, 0) (S.snd (S.Θ D.2))) ..

theorem power_mem {k : ℚ} (p : 0 ≤ k) : S.IsDenom (deg (k, k)) (S.theta (k, k)) := .theta ⟨Rat.cast_nonneg.2 p, Rat.cast_nonneg.2 p⟩

theorem rep_spec {g} (m : g ∈ 𝓒.cell ⊥) : ∃! i, (𝓒.rep l i).1⁻¹ * g ∈ 𝓒.cell l := (𝓒.exists_reps l).choose_spec g m

theorem coset_subset (i) : 𝓒.coset l i ⊆ 𝓒.set ⊥ := 𝓒.box_mono (fun _ m => by simpa using mul_mem (𝓒.rep l i).2 (𝓒.anti bot_le m)) subset_rfl

@[simp] theorem part_single (i) : part 𝓒 l {i} = 𝓒.coset l i := by simp [part]

theorem part_univ (l : ℒ) : part 𝓒 l .univ = 𝓒.set ⊥ := (Set.iUnion₂_subset fun i _ => coset_subset i).antisymm fun _ m =>
  let ⟨g, m, k⟩ := 𝓒.mem_box.1 m; let ⟨i, m, _⟩ := rep_spec (l := l) m; Set.mem_iUnion₂.2 ⟨i, by simp, 𝓒.mem_box.2 ⟨g, m, k⟩⟩

theorem exists_parent (le : l ≤ l') (i) : ∃ c, 𝓒.coset l' i ⊆ 𝓒.coset l c :=
  (rep_spec (𝓒.rep l' i).2).exists.imp fun _ m => 𝓒.box_mono (fun _ k => by simpa [mul_assoc] using mul_mem m (𝓒.anti le k)) subset_rfl

theorem glue_cosets {α : Type} [CompleteLattice α] (small : 𝓒.IsSmall S C) (F : Set (Label n) → α) (Z : Finset (Fin (𝓒.index l)))
    (h : ∀ Z Z', S.Separated 1 (part 𝓒 l Z) (part 𝓒 l Z') → part 𝓒 l Z ∪ part 𝓒 l Z' = part 𝓒 l (Z ∪ Z') → F (part 𝓒 l Z) ⊓ F (part 𝓒 l Z') ≤ F (part 𝓒 l (Z ∪ Z'))) :
    F (part 𝓒 l ∅) ⊓ ⨅ i ∈ Z, F (𝓒.coset l i) ≤ F (part 𝓒 l Z) := by
  have compact (Z) : IsCompact (part 𝓒 l Z) := Z.isCompact_biUnion fun i _ =>
    .mul (by simpa [Cells.shift] using 𝓒.compact_shift (𝓒.rep l i, 1) l) (by simpa using 𝓒.isCompact)
  have sub (Z) : part 𝓒 l Z ⊆ 𝓒.set ⊥ := Set.iUnion₂_subset fun i _ => coset_subset i
  induction Z using Finset.induction_on with
  | empty => exact inf_le_left
  | insert i Z ne k =>
    rw [Finset.iInf_insert, inf_left_comm, ← part_single]
    refine (inf_le_inf_left _ k).trans (h {i} Z (small.separated _ (sub _) _ (sub _) (compact _) (compact _) ?_) (Finset.set_biUnion_union ..).symm)
    rw [part_single]
    exact Set.disjoint_iUnion₂_right.2 fun j m => 𝓒.disjoint_box <| .inl <| Set.disjoint_left.2 fun g a b =>
      ne ((rep_spec (by simpa using mul_mem (𝓒.rep l i).2 (𝓒.anti bot_le a))).unique a b ▸ m)

theorem exists_translation {H : Type} [Group H] (a : 𝓒.Action S H) {g : H} (conj : ∀ h, (a.incl g)⁻¹⁻¹ * h * (a.incl g)⁻¹ ∈ 𝓒.cell l' ↔ h ∈ 𝓒.cell l) (i j) :
    (∃ x, (S.rels (𝓒.coset l i)).map (a.act (x, g)) = S.rels (𝓒.coset l' j)) ∧ S.colength (𝓒.coset l i) = S.colength (𝓒.coset l' j) := by
  have rep {l} (i) : ∃ x, 𝓒.coset l i = 𝓒.box (a.shift (x, 1) l) .univ := (a.dense (𝓒.rep l i) l).imp fun x m => congrArg (𝓒.box · _) <| Set.ext fun y =>
    .trans (by simp [mul_assoc]) (Subgroup.mul_mem_cancel_left _ m)
  obtain ⟨x, ex⟩ := rep i; obtain ⟨y, ey⟩ := rep j
  have eq : (S.rels (𝓒.coset l i)).map (a.act (y * g * x⁻¹, g)) = S.rels (𝓒.coset l' j) := by
    rw [ex, ey, ← a.map_rels, Gens.map_map, ← map_mul, a.map_rels]
    congr 2; ext z; simp [Cells.shift, ← conj, mul_assoc]
  refine ⟨⟨_, eq⟩, funext fun D => ?_⟩
  have := (a.respects (y * g * x⁻¹, g)).excess (𝔞 := {(0, 1)}) (Set.singleton_subset_iff.2 S.one_mem) (rels_subset (A := 𝓒.coset l i)) D
  rw [eq] at this
  simpa [colength_eq, Space₂.excess, Gens.map] using this.symm

theorem nearly_empty (f) : S.Nearly (part 𝓒 l ∅) 1 0 f := by
  rw [show part 𝓒 l ∅ = ⋃ i : Empty, i.elim by simp [part]]; exact nearly_iUnion nofun

theorem inf_rels (pure : S.IsPure) (h : S.Separated 1 U U') (D) :
    S.G (S.space₂.ideal S.Γ (S.rels U) D ⊓ S.space₂.ideal S.Γ (S.rels U') D) (S.space₂.ideal S.Γ (S.rels (U ∪ U')) D) = 0 := by
  obtain ⟨_, -, _, _, p⟩ := exists_partition (S := S) (U := (cond · U U')) (Set.union_eq_iUnion (s₁ := U) (s₂ := U')).subset fun
    | true => h.mono subset_rfl (by simp)
    | false => h.symm.mono subset_rfl (by simp)
  simpa [iInf_bool_eq] using p.inf_eq_zero pure D

theorem power_glues (pure : S.IsPure) (small : 𝓒.IsSmall S C) {k : ℝ} {D} (le : 2 * C ≤ k) (pos : (k, k) ≤ D) (c) :
    S.space₂.excess {((k, k), S.theta (k, k))} (S.rels (𝓒.coset l c) ∪ S.rels (part 𝓒 l {c}ᶜ)) D = 0 := by
  have ideal (A D) : S.ideal A 1 D = S.space₂.ideal S.Γ (S.rels A) D := (ideal_rels S.space₂ ..).symm
  have glue := small.glues (l := l) (𝓒.rep l) (fun i j m => (rep_spec (𝓒.rep l j).2).unique m (by simp)) (D - (C, C))
    (le_sub_iff_add_le.2 (le_trans (by constructor <;> dsimp <;> linarith) pos))
  rw [add_sub_cancel] at glue
  have inf := glue_cosets small (fun U => S.G.closure (S.ideal U 1 D)) {c}ᶜ fun _ _ sep e => by
    rw [← S.G.closure_inf, S.G.le_closure_iff, S.G.closure_left, ← e, ideal, ideal, ideal]; exact inf_rels pure sep D
  suffices S.G (S.im (S.theta (k, k)) (D - (k, k))) (S.ideal (𝓒.coset l c) 1 D ⊔ S.ideal (part 𝓒 l {c}ᶜ) 1 D) = 0 by
    rw [ideal, ideal] at this; rwa [Space₂.excess, Space₂.ideal_union, Space₂.ideal, iSup_singleton]
  replace glue := (S.G.comap_le (.single S.Λ (fun _ => S.Amb) c) ..).trans glue.le
  refine S.G.zero_trans (nonpos_iff_eq_zero.1 ((S.G.mono_left ?_).trans glue)) (S.G.le_closure_iff.1 fun ξ m => ?_)
  · refine le_trans ?_ (Submodule.le_comap_single_pi fun _ => S.im (S.theta (C, C)) (D - (C, C)))
    rintro _ ⟨ξ, x, rfl⟩
    have θ := IsDenom.theta (S := S) (D := (k, k) - (C, C)) (by constructor <;> dsimp <;> linarith [small.nonneg])
    refine ⟨S.theta ((k, k) - (C, C)) • ξ, by simpa only [sub_add_sub_cancel'] using! S.smul_mem θ.1 x, ?_⟩
    rw [DistribSMul.toLinearMap_apply, ← mul_smul, ← theta_add, add_sub_cancel]; rfl
  obtain ⟨_, ⟨ζ, z, rfl⟩, η, y, e⟩ := Submodule.mem_sup.1 m
  replace e (i) : ζ + η i = (Pi.single c ξ : _ → S.Amb) i := congrFun e i
  rw [← (e c).trans (Pi.single_eq_same ..)]
  refine add_mem (S.G.closure_mono le_sup_right (inf ⟨S.G.le_closure _ ?_, ?_⟩)) (S.G.le_closure _ (Submodule.mem_sup_left (y c trivial)))
  · rw [ideal]; simpa using S.space₂.smul_mem_ideal (X := S.Γ) (D := D) (𝔞 := S.rels _) (p := (0, 1)) ⟨S.one_mem, nearly_empty (𝓒 := 𝓒) (l := l) 1⟩ (ξ := ζ) (by simpa)
  simp only [SetLike.mem_coe, Submodule.mem_iInf]
  exact fun i m => S.G.le_closure _ (eq_neg_of_add_eq_zero_left ((e i).trans (Pi.single_eq_of_ne (by simpa using m) _)) ▸ neg_mem (y i trivial))

theorem exists_swaps {w N t : ℚ} (h : S.HasScalarDegreeExchange U (N, 0) (w / 2 * N, (1 + w) * N) (w / 2 * N, 0) (w * N + 1, 1)) (pos : 0 ≤ w * N) (le : N + w * N + 1 ≤ t) :
    ∃ p q, Swaps S U (t + p.1.1) p q ∧ t - N + w * N + q.1.1 = t + p.1.1 ∧ q.1.2 + ((1 + w) * N + 1) = p.1.2 := by
  obtain ⟨Z, b, E, E', σ, σ', d, d', comm, eq, each, onto⟩ := h
  obtain ⟨x, lx⟩ := exists_rat_gt E.1; obtain ⟨y, ly⟩ := exists_rat_gt E.2
  replace pos : (0 : ℝ) ≤ w * N := mod_cast pos
  replace le : (N + w * N + 1 : ℝ) ≤ t := mod_cast le
  have θ := IsDenom.theta (S := S) (D := (x - E.1, y - E.2 + 1)) ⟨sub_nonneg.2 lx.le, by dsimp; linarith⟩
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 eq
  dsimp at e₁ e₂
  refine ⟨((x + w / 2 * N, y + 1), σ * S.theta (w / 2 * N, 0) * S.theta (x - E.1, y - E.2 + 1)), ((x + N - w / 2 * N, y - (1 + w) * N), σ' * S.theta (x - E.1, y - E.2)),
    ⟨?_, ?_, fun {T} lt => ?_⟩, by dsimp; ring, by dsimp; ring⟩
  · convert (d.mul (.theta (D := (w / 2 * N, 0)) ⟨by dsimp; linarith, le_rfl⟩)).mul θ using 1
    ext <;> simp [Layer.deg_apply] <;> ring
  · convert d'.mul (.theta (D := (x - E.1, y - E.2)) ⟨sub_nonneg.2 lx.le, sub_nonneg.2 ly.le⟩) using 1
    ext <;> simp [Layer.deg_apply] <;> linarith
  replace lt : (y + 1 : ℝ) < T := mod_cast lt
  refine nonpos_iff_eq_zero.1 (((S.G.map_le (S.act (S.theta (x - E.1, y - E.2) * σ)) ..).trans
    (onto (t - N, T - y) ⟨by dsimp; linarith, by dsimp; linarith⟩).le).trans' (S.G.mono ?_ ?_))
  · simp only [Space₂.ideal, iSup_singleton]
    rintro _ ⟨ξ, m, rfl⟩
    refine ⟨_, ⟨S.theta (0, 1) • ξ, ?_, rfl⟩, ?_⟩
    · convert! S.smul_mem (IsDenom.theta (D := (0, 1)) ⟨le_rfl, zero_le_one⟩).1 m using 2
      ext <;> simp [Layer.deg_apply]; ring
    · simp only [DistribSMul.toLinearMap_apply, ← mul_smul, (theta_comm _ σ).eq, mul_assoc, ← theta_add]
      congr 3; ext <;> simp [add_comm]
  refine Submodule.map_le_iff_le_comap.2 (S.space₂.ideal_le_iff.2 ?_)
  rintro _ ⟨s, rfl⟩ ξ m
  have θ := (IsDenom.theta (S := S) (D := (x - E.1, y - E.2)) ⟨sub_nonneg.2 lx.le, sub_nonneg.2 ly.le⟩).1
  have : (S.theta (x - E.1, y - E.2) * σ) • s.1 • ξ = (σ' * S.theta (x - E.1, y - E.2)) • b s • ξ + (S.theta (x - E.1, y - E.2) * (σ * s - σ' * b s)) • ξ := by
    simp [(comm (S.theta _)).eq, mul_smul, sub_smul, smul_sub]
  refine Submodule.mem_comap.2 (Set.mem_of_eq_of_mem this (add_mem (S.space₂.smul_mem_ideal (p := (_, _)) (.inl rfl) ?_)
    (S.space₂.smul_mem_ideal (p := (_, _)) (.inr (mul_mem_rels θ (each s).2.2)) ?_)))
  · convert! S.smul_mem (each s).2.1 m using 2
    ext <;> simp [Layer.deg_apply] <;> ring
  · convert! m using 2
    ext <;> simp [Layer.deg_apply] <;> ring

end FormsAsCovers.Blur.ModuleRanks.Formula
