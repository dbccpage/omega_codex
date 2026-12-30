import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.KoszulHomology

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Compare

open QuaternionForms RamanujanBound Grand Submodule Hodge
open scoped ENNReal

variable {R V W : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {r : ℕ} {x y : Fin (r + 1) → Module.End R V} {p q n : ℤ}
  {A A' B S S' : Submodule R V} {N N' : Bool → Submodule R V} {η δ : ℝ≥0∞}

local notation "𝔤" => ParametrisedFamilies.gauge R

theorem gauge_all (l : 𝔤 A B ≤ η) : 𝔤 (all (ι := Idx r p) A) (all B) ≤ 2 ^ (r + 1) * η :=
  gauge_le_idx _ (fun T : Idx r p => .proj T) (fun T _ m => m T trivial) (fun _ m T _ => m T) fun _ => l

variable (A S N η) in
def IsNearIsoToQuotients : Prop := ∀ k, 𝔤 A (S ⊓ A ⊔ N k) ≤ η ∧ ∀ j, 𝔤 (S ⊓ N k) (N j) ≤ η

namespace IsNearIsoToQuotients

theorem mono (h : IsNearIsoToQuotients A S N η) (l : η ≤ δ) : IsNearIsoToQuotients A S N δ := fun k => ⟨(h k).1.trans l, fun j => ((h k).2 j).trans l⟩

theorem map (h : IsNearIsoToQuotients A S N η) {f : V →ₗ[R] W} (inj : Function.Injective f) : IsNearIsoToQuotients (A.map f) (S.map f) (fun k => (N k).map f) η := by
  simpa only [IsNearIsoToQuotients, ← Submodule.map_inf f inj, ← Submodule.map_sup, (𝔤).map_eq inj] using h

theorem subtype (h : IsNearIsoToQuotients A S N η) (le : ∀ k, N k ≤ A) : IsNearIsoToQuotients ⊤ (S.comap A.subtype) (fun k => (N k).comap A.subtype) η := fun k => by
  simp only [← (𝔤).map_eq A.injective_subtype, Submodule.map_sup, ← comap_inf, map_comap_subtype, inf_top_eq, map_subtype_top, inf_of_le_right (le _),
    inf_of_le_right (inf_le_right.trans (le k) : S ⊓ _ ≤ _), inf_comm A S]
  exact h k

theorem near (h : IsNearIsoToQuotients A S N η) (a : 𝔤 A A' ≤ δ ∧ 𝔤 A' A ≤ δ) (s : 𝔤 (S ⊓ A) S' ≤ δ ∧ 𝔤 S' S ≤ δ) (n : ∀ k, 𝔤 (N k) (N' k) ≤ δ ∧ 𝔤 (N' k) (N k) ≤ δ) : IsNearIsoToQuotients A' S' N' (η + 4 * δ) := by
  refine fun k => ⟨?_, fun j => ?_⟩
  · grw [(𝔤).triangle _ A, a.2, (𝔤).triangle _ (S ⊓ A ⊔ N k), (h k).1, (𝔤).sup_sup, (n k).1, (𝔤).inf_le_add, s.1, (𝔤).mono_left inf_le_right, a.1]; exact le_of_eq (by ring)
  grw [(𝔤).triangle _ (S ⊓ N k), (𝔤).inf_inf, s.2, (n k).2, (𝔤).triangle _ (N j), (h k).2, (n j).1]
  exact le_self_add (b := δ).trans_eq (by ring)

end IsNearIsoToQuotients

theorem gauge_map_le_add {S₁ B₁ C₁ : Submodule R W} (f : V →ₗ[R] W) (le : S ≤ A) (bot : B ≤ B₁.comap f) :
    𝔤 (A.map f) B₁ ≤ 𝔤 (A.map f) C₁ + (𝔤 A (S ⊔ B) + 𝔤 (S.map f) S₁ + 𝔤 (S₁ ⊓ C₁) B₁) := by
  grw [(𝔤).triangle _ ((S ⊔ B).map f) B₁, (𝔤).map_le, Submodule.map_sup, (𝔤).sup_le_add, (𝔤).eq_zero (map_le_iff_le_comap.2 bot), (𝔤).triangle (S.map f) (S₁ ⊓ C₁) B₁,
    (𝔤).inf_le_add, (𝔤).mono_left (Y := C₁) (map_mono le)]
  exact le_of_eq (by ring)

structure IsFlag {F : Type} [Ring F] (n : ℕ) (e : ℕ → F) : Prop where
  zero : e 0 = 0
  last : e n = 1
  mul (i j) : e i * e j = e (min i j)

theorem gauge_triangular {m} {e : ℕ → Module.End R V} {e' : ℕ → Module.End R W} {f g : V →ₗ[R] W} {B : Submodule R W} (idem : ∀ i v, e i (e i v) = e i v) (flag : IsFlag m e')
    (comm : ∀ i v, g (e i v) = e' i (g v)) (same : ∀ i v, e i v = 0 → e' (i + 1) (f v) = e' (i + 1) (g v)) (a : ∀ i, A ≤ A.comap (e i)) (b : ∀ i, B ≤ B.comap (e' i)) :
    𝔤 (A.map g) B ≤ 𝔤 (A.map f) B := by
  suffices ∀ i, 𝔤 ((A.map g).map (e' i)) B ≤ 𝔤 ((A.map f).map (e' i)) B by simpa [flag.last, Module.End.one_eq_id] using this m
  have mul (i j v) : e' i (e' j v) = e' (min i j) v := congr($(flag.mul i j) v)
  refine Nat.rec (by simp [flag.zero]) fun i ih => ?_
  have split (X : Submodule R W) := (𝔤).map_add_comap _ (b i) (X.map (e' (i + 1)))
  simp only [← map_comp, ← Module.End.mul_eq_comp, flag.mul, min_eq_left i.le_succ] at split
  rw [← split, ← split]
  refine add_le_add ih (((𝔤).mono_left ?_).trans_eq ((𝔤).sup_self ..))
  rintro _ ⟨⟨_, ⟨v, m, rfl⟩, rfl⟩, k⟩
  exact mem_sup.2 ⟨_, ⟨⟨_, ⟨_, sub_mem m (a i m), rfl⟩, same i _ (by simp [idem])⟩, by simp [mul, comm]⟩, _, k, by simp [mul, comm]⟩

namespace Ray

variable (M : Ray R V)

variable (y p q n) in
def rank : ℝ≥0∞ := 𝔤 ((all (M.top n)).map (diff y p q)) (all (M.bot (n + 1)))

variable (y) in
structure Acts : Prop where
  comm (i j) : Commute (y i) (y j)
  mem (i) : y i ∈ M.maps M 1

variable {M} {M' : Ray R V}

theorem Acts.sum_eq (h : M.Acts y) (p n) : M.homology y p n + M.rank y (p - 1) p (n - 1) + M.rank y p (p + 1) n = 𝔤 (all (ι := Idx r p) (M.top n)) (all (M.bot n)) := by
  rw [← (𝔤).map_add_comap _ (diff_mem (p := p) (q := p + 1) (h.mem · n |>.2)), add_comm]
  refine congrArg _ ((add_comm ..).trans ?_)
  rw [rank, sub_add_cancel, homology, ← (𝔤).sup_left, sup_of_le_right]
  exact map_le_iff_le_comap.2 fun v m => ⟨diff_mem (y := y) (A := M.top (n - 1)) (B := M.top n) (fun i => by simpa using (h.mem i (n - 1)).1) m, mem_comap.2 (by rw [diff_diff h.comm]; exact zero_mem _)⟩

theorem Acts.le_of_rank (h : M.Acts x) (k : M'.Acts y) (fin : 𝔤 (M.top n) ⊥ ≠ ∞) (len : 𝔤 (all (ι := Idx r p) (M'.top n)) (all (M'.bot n)) ≤ 𝔤 (all (ι := Idx r p) (M.top n)) (all (M.bot n)) + η)
    (rank : ∀ p q, ∀ m ∈ Set.Icc (n - 1) n, M.rank x p q m ≤ M'.rank y p q m + η) : M'.homology y p n ≤ M.homology x p n + 3 * η := by
  replace fin := (h.sum_eq p n).trans_ne (ne_top_of_le_ne_top (by finiteness) (gauge_all ((𝔤).anti_right bot_le)))
  rw [← h.sum_eq, ← k.sum_eq] at len
  refine ENNReal.le_of_add_le_add_right (ENNReal.add_ne_top.1 (add_assoc (M.homology x p n) .. ▸ fin)).2 (le_trans ?_ ((add_le_add_left len (η + η)).trans_eq (by ring)))
  grw [rank _ _ n (by simp), rank _ _ (n - 1) (by simp)]; exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
theorem homology_le_add_of_ties {A S : ℤ → Submodule R V} {N : ℤ → Bool → Submodule R V} (acts : ∀ k, Acts y ⟨A, (N · k)⟩) (fin : 𝔤 (A n) ⊥ ≠ ∞) (ties : ∀ m ∈ Set.Icc (n - 1) (n + 1), IsNearIsoToQuotients (A m) (S m) (N m) η)
    (keeps : ∀ m ∈ Set.Icc (n - 1) n, 𝔤 (⨆ i, (S m ⊓ A m).map (y i)) (S (m + 1)) ≤ η) (j k) : homology y p ⟨A, (N · j)⟩ n ≤ homology y p ⟨A, (N · k)⟩ n + 3 * (3 * (2 ^ (r + 1) * η)) := by
  have step {p q m m'} (a : m ∈ Set.Icc (n - 1) (n + 1)) (b : m' ∈ Set.Icc (n - 1) (n + 1)) (f : (Idx r p → V) →ₗ[R] Idx r q → V) (j k) (bot : all (N m j) ≤ (all (N m' j)).comap f)
      (l : 𝔤 ((all (S m ⊓ A m)).map f) (all (S m')) ≤ 2 ^ (r + 1) * η) : 𝔤 ((all (A m)).map f) (all (N m' j)) ≤ 𝔤 ((all (A m)).map f) (all (N m' k)) + 3 * (2 ^ (r + 1) * η) := by
    refine (gauge_map_le_add (S := all (S m ⊓ A m)) (S₁ := all (S m')) (C₁ := all (N m' k)) f (pi_mono fun _ _ => inf_le_right) bot).trans (add_le_add le_rfl (le_of_le_of_eq (add_le_add_three
      (le_trans ((𝔤).anti_right fun v h => ?_) (gauge_all (ties m a j).1)) l (le_trans ((𝔤).mono_left ?_) (gauge_all ((ties m' b k).2 j)))) (by ring)))
    · choose u a w b e using fun T => mem_sup.1 (h T trivial)
      exact mem_sup.2 ⟨u, fun T _ => a T, w, fun T _ => b T, funext e⟩
    exact fun v h T t => ⟨h.1 T t, h.2 T t⟩
  refine (acts k).le_of_rank (acts j) fin ?_ fun p q m h => step (m := m) (m' := m + 1) (by grind) (by grind) (diff y p q) k j (diff_mem ((acts k).mem · m |>.2)) ?_
  · have := step (p := p) (m := n) (m' := n) (by simp) (by simp) .id j k (comap_id _).ge
    rw [map_id, map_id] at this; exact this (gauge_all (((𝔤).eq_zero inf_le_left).trans_le bot_le))
  exact le_trans ((𝔤).mono_left (map_le_iff_le_comap.2 (diff_mem fun i => map_le_iff_le_comap.1 (le_iSup (fun i => (S m ⊓ A m).map (y i)) i)))) (gauge_all (keeps m h))

theorem Acts.le_of_flag (h : M.Acts x) (k : M.Acts y) (fin : 𝔤 (M.top n) ⊥ ≠ ∞) {m} {e : ℕ → Module.End R V} (flag : IsFlag m e) (mem : ∀ i, e i ∈ M.maps M 0)
    (comm : ∀ i j, Commute (e i) (x j)) (same : ∀ i j v, e i v = 0 → e (i + 1) (y j v) = e (i + 1) (x j v)) : M.homology y p n ≤ M.homology x p n := by
  replace mem (i) (a : ℤ) := mem i a
  simp only [add_zero] at mem
  refine (h.le_of_rank (η := 0) k fin le_self_add fun p q a _ => le_add_right (gauge_triangular (m := m) (e := fun i => (e i).compLeft _) (e' := fun i => (e i).compLeft _)
    (fun i v => funext fun T => by simpa using congr($(flag.mul i i) (v T))) ⟨by rw [flag.zero]; rfl, by rw [flag.last]; rfl, fun i j => by rw [← flag.mul]; rfl⟩
    (fun i v => (diff_comm _ (fun j => LinearMap.congr_fun (comm i j)) v).symm) (fun i v z => funext fun U => ?_) (fun i _ v T t => (mem i _).1 (v T t))
    fun i _ v T t => (mem i _).2 (v T t))).trans (by simp)
  simp [diff_apply, fun T j => same i j (v T) (congrFun z T)]

end Ray

end FormsAsCovers.Summit.Robustness.Compare
