import Gln.GaussianModel.Varieties.Descent.WildModules
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
open GaussianFoundations (Site)
variable {F R ν : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R} {M M' : Model R S γ.n} {D D' : Set Site}
  {N : Problem S (UltraPower R γ.filter) Unit} {x y : S.ι → ℝ}
local notation "𝕌" => UltraPower R γ.filter

theorem Model.thickAt_le (d : Disjoint M.sites M'.sites) (i) : M.thickAt M' i ≤ M'.thickAt M i := by
  rw [thickAt, thickAt, dite_eq_left d, dite_eq_left d.symm]
  refine fun v m => (Real.mem_cond _).2 fun l => Set.mem_of_eq_of_mem ?_ (Omega.swap_mem ((Real.mem_cond _).1 m l))
  rw [Real.slice_prod_left, Real.slice_prod_right]; simp

theorem Model.port (h : M.Has x) : Port γ.all M.sites M.C x (M.deg γ.filter x) (M.mark γ.filter) := ⟨M, h, rfl, rfl, rfl, rfl⟩

variable [RamanujanBound.IsHard (lin R)] [AlgClosed R]

set_option maxHeartbeats 600000 in
theorem Model.exists_tuple (h : M.Has x) (c : N.Countable) (l : N.LiesOn (M.sites ∪ D)ᶜ) (cD : D.Countable) (d : Disjoint M.sites D) : ∃ f : Option S.Spot → 𝕌, Lies Dᶜ f ∧
    (∀ j, pre ⊥ (f j) = M.deg _ x ⊓ M.sol id N ⊓ j.elim ⊤ (M.mark _ ·.mark)) ∧ ∀ (s : Finset S.Spot) (w : Option S.Spot → 𝕌) A, N.LiesOn A → Lies Aᶜ w →
      γ.all.dim (N ∪ (fun j => (j.elim .zero (·.mark), fun _ => w j)) '' s.insertNone) x = M.C * Marked.pair s w f := by
  have := c.to_subtype
  let m (j : Option S.Spot) := M.deg γ.filter x ⊓ M.sol id N ⊓ j.elim ⊤ (M.mark _ ·.mark)
  have fin j : Module.Finite 𝕌 (m j) := by cases j <;> dsimp only [m, Option.elim] <;> infer_instance
  have lies {T} (a : M.sites ⊆ T) (b : N.LiesOn T) : Lies T m := have k c := ((port h).lies.2 c).mono a
    lies_pi.2 fun j => lies_inf (lies_inf ((port h).lies.1.mono a) (lies_meet (γ' := γ.all) c k b)) (by cases j; exacts [lies_top, k _])
  choose f e using fun j => (⟨_, (exists_projects (m j)).choose_spec.eq_pre⟩ : ∃ f, m j = pre ⊥ f)
  obtain ⟨g, fix, o⟩ := (lies d.subset_compl_right fun c k a => (l c k a).mono (Set.compl_subset_compl.2 Set.subset_union_right)).exists_copy cD (Nominal.lies f)
  replace e j : m j = pre ⊥ ((g • f) j) := (congrFun fix j).symm.trans (by simp [e j])
  refine ⟨_, o, (e · |>.symm), fun s w A a b => ?_⟩
  obtain ⟨B, sub, cB, a⟩ := (lies_pi.2 fun c : N => a c c.2 ()).exists_countable
  obtain ⟨k, fix, o⟩ := exists_move_into b cB (T := (M.sites ∪ B)ᶜ) ((Angles.Exact.exists_onto_compl (M.countable.union cB)).elim fun e r => r ▸ Set.infinite_range_of_injective e.2)
    (Set.disjoint_compl_right_iff_subset.2 Set.subset_union_right)
  replace o := o.mono (Set.union_subset (fun _ m => absurd (sub m.2) m.1) subset_rfl)
  have o' j := (o.apply j).mono (Set.compl_subset_compl.2 Set.subset_union_left)
  have type : HasType m (Marked.pair · · (g • f)) := ⟨fun j _ h => ⟨h.1, trivial⟩, _, e, fun _ _ => rfl⟩
  replace type := type.eq (s := s) ((lies Set.subset_union_left fun c m _ => (a.apply ⟨c, m⟩).mono Set.subset_union_right).apart o disjoint_compl_right)
  have moved : Problem.map (RamanujanBound.copyAlong k.toEmbedding) (N ∪ (fun j : Option S.Spot => (j.elim .zero (·.mark), fun _ => w j)) '' s.insertNone) =
      N ∪ (fun j : Option S.Spot => (j.elim .zero (·.mark), fun _ => (k • w) j)) '' s.insertNone := by
    rw [Product.copy_smul, Problem.map, Set.image_union, Set.image_image]
    exact congrArg (· ∪ _) (Set.EqOn.image_eq_self (s := N) (f := Prod.map id ((k • ·) ∘ ·)) fun c m => Prod.ext rfl (funext fun _ => congrFun (a.fixed fix) ⟨c, m⟩))
  rw [← Product.dim_copy (S := S) (α := Unit) γ.all _ k.toEmbedding, moved, (port h).dim, ← pair_smul k 1, one_smul, type]
  swap; · rintro c (m | ⟨j, -, rfl⟩) a; exacts [(l c m a).mono (Set.compl_subset_compl.2 Set.subset_union_left), o' j]
  refine congrArg (fun X : Submodule 𝕌 𝕌 => _ * rdim 𝕌 X) (Submodule.ext fun v => ?_)
  rw [Submodule.mem_inf, mem_meet]
  simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_image, Finset.mem_coe, Finset.forall_mem_insertNone]
  have keep j (top : v ∈ m none) := (keeps_apart (((lies Set.subset_union_left fun c m _ => (a.apply ⟨c, m⟩).mono Set.subset_union_right).apply none).apart
    (o.apply j) disjoint_compl_right) v top).1
  have zero {v} (m : v ∈ M.deg γ.filter x) : v ∈ M.mark γ.filter .zero ↔ v = 0 := by simpa only [bot_sup_eq] using! (port h).zero lies_bot m
  constructor
  · rintro ⟨a, b, c, d⟩
    have top : v ∈ m none := ⟨⟨a, M.mem_sol.2 b⟩, trivial⟩
    exact ⟨⟨top, (zero (keep none top).1).1 c⟩, (Submodule.mem_iInf _).2 fun p => ⟨keep p.1 top, d p.1 p.2⟩⟩
  · rintro ⟨⟨top, c⟩, d⟩
    exact ⟨top.1.1, M.mem_sol.1 top.1.2, (zero (keep none top).1).2 c, fun p m => ((Submodule.mem_iInf _).1 d ⟨p, m⟩).2⟩

variable (Z : RamanujanBound.Variety Qbar) [Embedded Z S] [Fintype ν] (c : ν → ℝ) (Y : ν → Submodule (UltraPower R γ.filter) (UltraPower R γ.filter))

variable (M D x) in
def Hidden (a₀ : ℕ) : Prop := ∃ N : ν → Problem S 𝕌 Unit, (∀ k, γ.all.RegularFrom a₀ (N k) ∧ (N k).LiesOn Dᶜ ∧ M.deg _ x ⊓ M.sol id (N k) = M.deg _ x ⊓ Y k) ∧
  letI η := ∑ k, c k • Λ.cast γ.all γ (γ.all.cl Z (N k)); η ≠ 0 ∧ ∀ y ∈ γ.rational Z, Λ.dot η y = 0

variable (γ ν) in
def Steps (K : Smoother R S) (a₁ a₂ : ℕ) : Prop := ∀ {M M' : Model R S γ.n} {D D' a₀} {y : S.ι → ℝ} {a : ℕ} {c : ν → ℝ} {Y}, Hidden M D (fun _ => a) Z c Y a₀ → a₀ + a₂ ≤ a → K.a ≤ a → (∀ k, K.a ≤ y k) →
  M.Has (fun _ => a) → M'.Has y → M.sites ∪ D' ⊆ D → D'.Countable → Disjoint M.sites D' → M'.sites ⊆ D' → Hidden M' D' y Z c (fun k => M'.diag _ M ⊓ (M.deg _ (fun _ => a) ⊓ Y k)) a₁

variable (γ) in
theorem exists_steps [RamanujanBound.IsHard (lin F)] [γ.HasSections] : ∃ a₁ a₂, ∀ (ν : Type) [Fintype ν] K, Steps ν γ Z K a₁ a₂ := by
  obtain ⟨a₁, a₂, u, mem, unit, h⟩ := γ.exists_omega Z
  refine ⟨a₁, a₂, fun ν _ K M M' D D' a₀ y a c Y ⟨N, p, ne, perp⟩ le la ly has has' sub cD d own => ?_⟩
  choose f lies ker model using fun k => M.exists_tuple has (p k).1.1 (fun c m a => ((p k).2.1 c m a).mono (Set.compl_subset_compl.2 sub)) cD d
  choose reg cl using fun k => h a₀ a (N k) M.C (f k) le (p k).1 (Nat.cast_pos.2 M.pos) (model k)
  refine ⟨fun k => problem dual (f k), fun k => ⟨reg k, liesOn_problem (lies k), ?_⟩, ?_⟩
  · have o := (lies k).mono (Set.compl_subset_compl.2 own)
    replace d := d.mono_right own
    have top : Lies M'.sitesᶜ (M.deg γ.filter (fun _ => a) ⊓ M.sol id (N k)) := by simpa only [ker, Option.elim, inf_top_eq] using lies_pre lies_bot (o.apply none)
    have symm := K.thick γ.pos γ.filter M M' _ y (by simpa using fun _ => la) ly has has' d
    rw [funext fun i => (M.thickAt_le d i).antisymm (M'.thickAt_le d.symm i), inf_comm (M.deg ..), K.thick γ.pos γ.filter M' M y _ ly (by simpa using fun _ => la) has' has d.symm] at symm
    rw [show M'.sol id _ = _ from (M'.port has').meet_eq o, iInf_option]
    simp only [← (p k).2.2, show ∀ x, γ.all.emb x = x from fun _ => rfl, ker, Option.elim, inf_top_eq, inf_comm (M'.diag ..)]
    refine Submodule.ext fun v => and_congr_right fun m => (and_congr_left' ((M'.port has').zero top m)).trans (and_congr_right fun t =>
      .trans ?_ (and_congr_right_iff.1 (SetLike.ext_iff.1 symm v) ⟨m, t.1⟩).symm)
    simp only [SetLike.mem_coe, Submodule.mem_iInf]
    exact forall_congr' fun p => mem_sup_inf (((M'.lies_mark _).apply _).apart top disjoint_compl_right) (((M'.lies_mark _).apply _).apart ((M.lies_mark _).apply _) d.symm) t
  have dim k : γ.all.dim (N k) (fun _ => a) = Λ.dot (Λ.cast γ.all γ (γ.all.cl Z (N k))) (Λ.line Z γ fun _ => a) := by
    rw [γ.all.dim_eq_chi Z fun b l => (p k).1.2 b fun j => le_trans (by simp; omega) (l j), Λ.dot_comm, ← γ.toAll.cast_dot, γ.toAll.cast_line, Λ.dot_def]; simp; rfl
  have : ∑ k, c k • Λ.cast γ.all γ (γ.all.cl Z (problem dual (f k))) = -(M.C : ℝ)⁻¹ • (u * Λ.line Z γ (fun _ => a) * ∑ k, c k • Λ.cast γ.all γ (γ.all.cl Z (N k))) := by
    have z := perp _ (Germs.line_mem a)
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, ← dim] at z
    rw [neg_smul, ← smul_neg, eq_inv_smul_iff₀ (by simp [M.pos.ne']), eq_neg_iff_add_eq_zero, ← zero_smul ℝ 1, ← z, Finset.smul_sum, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_assoc, ← cl, smul_add, mul_smul_comm, smul_comm]; rfl
  rw [this]
  exact ⟨smul_ne_zero (by simp [M.pos.ne']) ((unit.mul (isUnit_line Z a)).mul_right_eq_zero.not.2 ne), fun y m => by
    rw [Λ.dot.map_smul₂, dot_mul, perp _ (Germs.mul_mem (Germs.mul_mem mem (Germs.line_mem a)) m), smul_zero]⟩

variable {Z c Y} {K : Smoother R S} {a₀ a₁ a₂ a : ℕ}

theorem Steps.chain (s : Steps ν γ Z K a₁ a₂) (big : a₁ + a₂ ≤ K.a) (P : Middle R S γ.n K.a (K.l + 1)) (h : Hidden M D (fun _ => a) Z c Y a₀) (le : a₀ + a₂ ≤ a) (la : K.a ≤ a) (ly : ∀ k, K.a ≤ y k)
    (has : M.Has fun _ => a) (has' : M'.Has y) (sub : M.sites ∪ (P.sites ∪ D') ⊆ D) (cD : D'.Countable) (d : Disjoint M.sites (P.sites ∪ D')) (d' : Disjoint P.sites D') (own : M'.sites ⊆ D') :
    Hidden M' D' y Z c (fun k => P.chain _ M' M ⊓ (M.deg _ (fun _ => a) ⊓ Y k)) a₁ := by
  rw [Set.union_subset_iff, Set.union_subset_iff] at sub
  rw [Set.disjoint_union_right] at d
  rw [P.chain_eq, show ⨅ k, (P.nth k).deg γ.filter (fun _ => (K.a + K.a : ℕ)) = ⨅ N ∈ List.ofFn P.nth, N.deg _ fun _ => (K.a + K.a : ℕ) by
    ext; simp only [Submodule.mem_iInf, List.forall_mem_ofFn_iff]]
  have all : ∀ N ∈ List.ofFn P.nth, N.Has (fun _ => (K.a + K.a : ℕ)) ∧ N.sites ⊆ P.sites ∧ Disjoint N.sites D' :=
    List.forall_mem_ofFn_iff.2 fun k => ⟨fun i => (P.Γ_eq i).ge, P.subset k, d'.mono_left (P.subset k)⟩
  have dis : (List.ofFn P.nth).Pairwise (Disjoint ·.sites ·.sites) := List.pairwise_ofFn.2 fun _ _ l => P.disjoint l.ne
  generalize List.ofFn P.nth = L at all dis
  clear d'
  induction L generalizing M' D' y with
  | nil => simpa only [List.not_mem_nil, iInf_false, iInf_top, List.nil_append, path, top_inf_eq, inf_top_eq] using s h le la ly has has' (Set.union_subset sub.1 sub.2.2) cD d.2 own
  | cons N L ih =>
    obtain ⟨hN, sN, dN⟩ := all N (by simp)
    convert s (ih (D' := N.sites ∪ D') (by simp) hN ⟨sub.1, sub.2.1, Set.union_subset (sN.trans sub.2.1) sub.2.2⟩ (N.countable.union cD) ⟨d.1, (d.1.mono_right sN).union_right d.2⟩
      Set.subset_union_left (fun _ m => (all _ (.tail _ m)).imp_right (.imp_right (List.rel_of_pairwise_cons dis m).symm.union_right)) dis.of_cons)
      (by omega) (by omega) ly hN has' subset_rfl cD dN own using 2
    ext; simp only [List.cons_append, path, Submodule.mem_inf, Submodule.mem_iInf (ι := Model ..), Submodule.mem_iInf (ι := _ ∈ _), List.forall_mem_cons]; tauto
end GaussianVarieties.Descent
