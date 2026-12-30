import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Completeness

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations Maass RankTwoForms ValuedField Half Filter MeasureTheory MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

namespace Bop

variable [SaturatedField K]

theorem exists_lattice_limit {M : ℕ → K.Mod Unit} (w : M 0 ≲ ball 0) (a : Antitone M) (h : ∀ n k : ℕ, M n ≤ M k ⊔ ball n) :
    ∃ b : Bop K, ∀ n : ℕ, b.lattice ≤ M n ∧ M n ≤ b.lattice ⊔ ball n := by
  choose b e using fun n => exists_lattice (M n) (w.imp fun _ l => le_trans (by gcongr; exact a n.zero_le) l)
  choose p q using fun n : ℕ => exists_lattice (K := K) (ball n)
  simp only [← e, ← q, lattice_le_sup₂_iff, lattice_le_iff] at h ⊢
  choose c c1 ec using fun n k => lattice_le_iff.1 (show (b (n ⊔ k)).lattice ≤ (b n).lattice by rw [e, e]; exact a le_sup_left)
  choose d f d1 f1 ed using h
  obtain ⟨x, k, l⟩ := exists_limit_free atTop (fun t (o : Option (ℕ × Fin 5)) => o.elim (b t) fun (n, i) => ![b n, p n, c n t, d n t, f n t] i) <| by
    rintro (_ | ⟨n, i⟩)
    · exact ⟨‖b 0‖, .of_forall fun t => norm_le_of_lattice_le ((e t).trans_le ((a t.zero_le).trans (e 0).ge))⟩
    · refine ⟨‖b n‖ ⊔ ‖p n‖ ⊔ 1, .of_forall fun t => ?_⟩; fin_cases i <;> simp [c1, d1, f1]
  refine ⟨x none, fun n => ?_⟩
  let v (i : Fin 5) := FreeRing.of (some (n, i))
  have u := k (some (n, 0)) (b n) fun _ => rfl; have u' := k (some (n, 1)) (p n) fun _ => rfl
  refine ⟨⟨_, l (v 2) 1 (by simp [v, c1]), ?_⟩, _, _, l (v 3) 1 (by simp [v, d1]), l (v 4) 1 (by simp [v, f1]), ?_⟩
  · simpa [v, u, sub_eq_zero] using l (.of none - v 0 * v 2) 0 ((eventually_ge_atTop n).mono fun t o => by simp [v, ← ec, o])
  · simpa [v, u, u', sub_eq_zero] using l (v 0 - (.of none * v 3 + v 1 * v 4)) 0 (.of_forall fun t => by simp [v, ← ed])

theorem exists_isLUB {α : Type} {a : α → Bop K} {t : ℝ} (h : ∀ j, (a j).lattice ≤ ball t) :
    ∃ b : Bop K, ∀ N, b.lattice ≤ N ↔ ∀ j, (a j).lattice ≤ N := by
  have (n : ℕ) : ∃ M : K.Mod Unit, ∀ N, M ≤ N ↔ ball n ≤ N ∧ ∀ j, (a j).lattice ≤ N :=
    ⟨_, fun N => (hasSup_of_le (Y := fun o : Option α => o.elim (ball n) fun j => (a j).lattice) (X := ball n ⊔ ball t)
      (Option.rec le_sup_left fun j => le_sup_of_le_right (h j)) none (by dsimp; within)).le_iff.trans Option.forall⟩
  choose M e using this
  have u (n) := (e n _).1 le_rfl
  obtain ⟨b, k⟩ := exists_lattice_limit (M := M)
    (within_ball_iff.2 ⟨t ⊓ 0, (e ..).2 ⟨by gcongr; simp, fun j => (h j).trans (by gcongr; simp)⟩⟩)
    (fun m n l => (e ..).2 ⟨le_trans (by gcongr) (u m).1, (u m).2⟩) fun n k => (e ..).2 ⟨le_sup_right, fun j => le_sup_of_le_left ((u k).2 j)⟩
  have lim {c : Bop K} {N} (l : ∀ n : ℕ, c.lattice ≤ N ⊔ ball n) : c.lattice ≤ N :=
    le_of_forall_le_sup_ball (fun s => (l ⌈s⌉₊).trans (by gcongr; exact Nat.le_ceil s)) c.lattice_within
  exact ⟨b, fun N => ⟨fun l j => (lim fun n => ((u n).2 j).trans (k n).2).trans l,
    fun l => lim fun n => (k n).1.trans ((e ..).2 ⟨le_sup_right, fun j => le_sup_of_le_left (l j)⟩)⟩⟩

end Bop

namespace Lam.Label.Source

variable {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H]
  {L : Label K P Γ H} {j j' : Cocycle σ P Γ} (T : L.Source j) (T' : L.Source j') {ρ ρ' : σ → H → P → ℝ≥0}

theorem exists_basis (w : IsWeight ρ) : ∃ b : Bop K, ∀ N, b.lattice ≤ N ↔ ∀ s ∈ L.sections j, L.Le s ρ → (T.code s).lattice ≤ N := by
  lamination_instances P Γ H
  have (z : P) : ∃ C, ∀ s, L.Le s ρ → ‖s z‖ ≤ C :=
    let ⟨R, m⟩ := exists_region z; let ⟨t, l⟩ := (w.eventually_le R L.bounded).exists
    ⟨_, fun s h => (h.bdd (l.mono fun _ l g m => l g (subset_closure m))).norm_le m⟩
  choose C c using this
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt (∑ z ∈ T.points, ‖T.inv z‖ * C z) (one_lt_ell : (1 : ℝ) < ℓ)
  simpa using Bop.exists_isLUB (a := fun s : {s // s ∈ L.sections j ∧ L.Le s ρ} => T.code s) (t := -n) fun s => Bop.norm_le_iff.1 <| by
    rw [neg_neg, Real.rpow_natCast, code_apply]
    exact (norm_sum_le_of_le _ fun z _ => norm_mul_le_of_le le_rfl (c z _ s.2.2)).trans l.le

@[irreducible] def basis (w : IsWeight ρ) : Bop K := (T.exists_basis w).choose

variable (w : IsWeight ρ) (w' : IsWeight ρ')

theorem basis_le {N} : (T.basis w).lattice ≤ N ↔ ∀ s ∈ L.sections j, L.Le s ρ → (T.code s).lattice ≤ N := by
  rw [basis]; exact (T.exists_basis w).choose_spec N

theorem range_basis : (Bop.val (T.basis w)).range = T.sub (L.T j ρ) := by
  lamination_instances P Γ H
  refine eq_of_forall_ge_iff fun X => ?_
  rw [← Bop.span_lattice, span_le_iff, basis_le, T.sub_of_le (A := L.T j ρ) inf_le_left, opSpan_le_iff]
  simp only [← span_le_iff, Bop.span_lattice]
  refine ⟨?_, fun h s m l => h _ ⟨s, ⟨m, Submodule.subset_span l⟩, rfl⟩⟩
  rintro h _ ⟨s, m, rfl⟩
  obtain ⟨m, t, l⟩ := (L.mem_T w).1 m
  have e : T.code s = T.code (op (dilate K (-t)) • s) * dilate K t := by simp [mul_assoc, ← dilate_add]
  refine le_trans ?_ (h (op (dilate K (-t)) • s) (Submodule.smul_mem _ _ m) (by simpa [← mul_assoc, ← size_add] using l.smul (norm_dilate (-t)).le))
  rw [e, Bop.range_mul]; exact Lin.Map.image_mono _ le_top

theorem exists_integral (Φ : L.End) (h : ∀ s ∈ L.sections j, L.Le s ρ → Φ s ∈ L.sections j' ∧ L.Le (Φ s) ρ') :
    ∃ c : Bop K, ‖c‖ ≤ 1 ∧ T'.code (Φ T.sec) * T.basis w = T'.basis w' * c := by
  rw [← Bop.lattice_le_iff, Bop.lattice_mul, act_le_iff, basis_le]
  intro s m l
  rw [← act_le_iff, ← Bop.lattice_mul, ← T.code_map T' Φ m]
  exact (T'.basis_le w').1 le_rfl _ (h s m l).1 (h s m l).2

theorem exists_le_iff_forall_norm_mul_le_one (n : IsNef ρ) : ∃ Q : Set (Bop K), (∀ q ∈ Q, q.On T.sites) ∧ ∀ a, L.Le (op a • T.sec) ρ ↔ ∀ q ∈ Q, ‖q * a‖ ≤ 1 := by
  lamination_instances P Γ H
  obtain ⟨𝕜, f⟩ := L.exists_field n
  replace f (s) := f s 0; simp only [size_zero, one_mul] at f
  refine ⟨{q | q.On T.sites ∧ ∀ a, L.Le (op a • T.sec) ρ → ‖q * a‖ ≤ 1}, fun _ => And.left, fun a => ⟨fun l q m => m.2 a l, fun h =>
    ⟨((Submodule.mem_iInf _).1 (Submodule.smul_mem _ _ T.sec_mem) 1).2, 𝕜, fun R Z τ m l A q o k => ?_⟩⟩⟩
  have e (a : Bop K) : ∑ z ∈ A, ordOp K L.chart (q z) * (L.cut Z * (op a • T.sec) z) = (∑ z ∈ A, ordOp K L.chart (q z) * (L.cut Z * T.sec z)) * a := by
    simp [Finset.sum_mul, mul_assoc]
  exact e a ▸ h _ ⟨.sum fun z _ => ((on_ordOp ..).mono T.chart_subset).mul (((L.on_cut Z).mono T.label_subset).mul (T.on_sec z)),
    fun b u => e b ▸ f _ u R Z τ m l A q o k⟩

structure Coord (ρ : σ → H → P → ℝ≥0) (S : Set Site) where
  (b e : Bop K)
  on_b : b.On S
  on_e : e.On S
  norm_e : ‖e‖ ≤ 1
  idem : e * e = e
  inj {x y} : b * x = b * y ↔ e * x = e * y
  range_b : (Bop.val b).range = T.sub (L.T j ρ)
  le_b : L.Le (op b • T.sec) ρ
  spans {s} : s ∈ L.sections j → L.Le s ρ → (T.code s).lattice ≤ b.lattice

theorem nonempty_coord (n : IsNef ρ) {S : Set Site} (c : S.Countable) (d : Disjoint T.sites S) : Nonempty (T.Coord ρ Sᶜ) := by
  obtain ⟨Q, o, q⟩ := T.exists_le_iff_forall_norm_mul_le_one n
  have key (a : Bop K) : a.lattice ≤ (T.basis n.1).lattice → L.Le (op a • T.sec) ρ := fun l => (q a).2 fun r m => by
    rw [Bop.norm_le_one_iff, Bop.lattice_mul, act_le_iff]
    refine l.trans ((T.basis_le _).2 fun s k l => ?_)
    rw [← act_le_iff, ← Bop.lattice_mul, ← Bop.norm_le_one_iff]; exact (q _).1 (by rwa [T.code_smul_sec k]) r m
  have up := (T.basis_le n.1).1 le_rfl
  obtain ⟨g, V, f, -, -, d', off⟩ := exists_perm_fresh T.countable c (Bop.val (T.basis n.1)).graph
  have off : (g • T.basis n.1).On Sᶜ := by rw [Bop.On, Bop.val_perm, ← Hom.map_graph]; sites
  have mv {g : Equiv.Perm Site} (f : ∀ s ∈ T.sites, g s = s) : ValuedField.move g (T.basis n.1).lattice ≥ (T.basis n.1).lattice := (T.basis_le _).2 fun s m l => by
    have f' (s : Site) (m : s ∈ T.sites) : g⁻¹ s = s := by rw [Equiv.Perm.inv_eq_iff_eq, f s m]
    have := up (op (g⁻¹ • T.code s) • T.sec) (Submodule.smul_mem _ _ T.sec_mem) <| (q _).2 fun r k => by
      rw [← (o r k).fixed f', ← smul_mul', Bop.norm_perm]; exact (q _).1 (by rwa [T.code_smul_sec m]) r k
    rw [map_smul, op_smul_eq_mul, ← proj, ← T.on_proj.fixed f', ← smul_mul', T.proj_mul_code m] at this
    grw [← this, ← Bop.lattice_perm, smul_inv_smul]
  have same : (g • T.basis n.1).lattice = (T.basis n.1).lattice := by
    refine le_antisymm ?_ (by simpa using mv f)
    nth_grw 1 [Bop.lattice_perm, ← mv (g := g⁻¹) fun s m => by rw [Equiv.Perm.inv_eq_iff_eq, f s m], ← Bop.lattice_perm, ← Bop.lattice_perm, smul_inv_smul]
  generalize g • T.basis n.1 = b at off same
  obtain ⟨z, oz, l, i, r⟩ := Bop.exists_proj_off c (X := (Bop.val b).ker) (by sites)
  have ker (x) : b * x = 0 ↔ (1 - z) * x = 0 := by
    have (y : Unit → K.M) : y ∈ (Bop.val b).ker ↔ y = Bop.val z y := by
      rw [← r, Lin.Map.range, Lin.Map.mem_image]; exact ⟨by rintro ⟨y, -, rfl⟩; exact congrArg (Bop.val · y) i.symm, fun e => ⟨y, trivial, e.symm⟩⟩
    simp_all [← Bop.val_injective.eq_iff, DFunLike.ext_iff, sub_eq_zero]
  exact ⟨b, 1 - z, off, .sub .one oz, by grw [sub_eq_add_neg, IsUltrametricDist.norm_add_le_max]; simpa, IsIdempotentElem.one_sub i,
    fun {x y} => by simpa only [mul_sub, sub_eq_zero] using ker (x - y),
    by rw [← Bop.span_lattice, same, Bop.span_lattice, range_basis], key _ same.le, fun m l => same ▸ up _ m l⟩

end Lam.Label.Source

end SteinbergRankThree
