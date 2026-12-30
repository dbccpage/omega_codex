import Gln.GaussianModel.Varieties.Product.ApproximatelyIsomorphicModules
import Gln.GaussianModel.Varieties.CycleClasses.CycleClass

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety GaussianVarieties.Class Function CategoryTheory Family TensorProduct Marked
open Omega (rows Sub)
open Fintype (card)

variable {F R κ α ν : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype κ] [Fintype α] [Fintype ν] [DecidableEq κ] [DecidableEq α] {S T : Blocks} {γ : Germs F R}

variable (γ) in
theorem dim_all (W : Problem S F α) (a) : γ.all.dim (W.map γ.emb) a = γ.dim W a := γ.toAll.dim_map ..

variable (γ) in
theorem defect_all (W : Problem S F α) (a) : γ.all.defect (W.map γ.emb) a = γ.defect W a := γ.toAll.defect_map ..

theorem tendsto_twist {P : ℕ → Problem T R α} {W : Problem T F α} (fin : ∀ i, (P i).Finite)
    (h : ∀ {I : Type} [Fintype I] {φ} {d : I → _}, Problem.Tame φ d → Tendsto (fun i => γ.scaled φ (P i) i) γ.filter (𝓝 (γ.limit φ W))) (a : T.ι → ℝ) (j : ℕ) :
    letI M (i) := (reps (T.var Qbar) γ P i).twist ((T.embedded Qbar).degree (γ.round a i)); letI x := axesAt (T.var Qbar) γ id
    Tendsto (fun i => Class.dim (M i) ((j : ℤ) • (x i).deg) / T.volAt (γ.n i)) γ.filter (𝓝 (γ.dim W (a · + j))) ∧
      Tendsto (fun i => defect (M i) (x i).form ((j : ℤ) • (x i).deg) / T.volAt (γ.n i)) γ.filter (𝓝 (γ.defect W (a · + j))) := by
  have this (i) : (j : ℤ) • (axesAt (T.var Qbar) γ id i).deg + (T.embedded Qbar).degree (γ.round a i) = (T.embedded Qbar).degree (γ.round (a · + j) i) :=
    (add_comm ..).trans (round_add γ a (fun _ => j) i).symm
  simp only [dim_twist, defect_twist, this]
  exact ⟨(h (Problem.tame_size _)).congr fun i => congrArg (· / _) ((realises_rep _ _ (fin i)).choose_spec.dim _).symm,
    (h (Problem.tame_homology _)).congr fun i => congrArg (· / _) (defect_rep _ (fin i) _).symm⟩

theorem twist_round (M : Family (T.var Qbar) R ℕ) (j : ℤ) :
    M.twist (axesAt (T.var Qbar) γ id) j = ⟨fun i => (M i).twist ((T.embedded Qbar).degree (γ.round (fun _ => j) i))⟩ := by
  unfold Family.twist; congr 1; exact funext fun i => congrArg _ (zsmul_unit ..)

theorem steady_reps {P : ℕ → Problem T R α} (fin : ∀ i, (P i).Finite) (g) : Steady γ ((reps (T.var Qbar) γ P).twist (axesAt _ γ id) g) 1 := fun j _ =>
  have ⟨C, C0, h⟩ := γ.exists_finrank_le (S := T) fun _ => (j + g : ℤ)
  ⟨card α * C, by positivity, fun i => by
    rw [dim_twist, ← add_smul, Pi.one_apply, one_mul, mul_assoc]
    exact (dim_rep _ (fin i) _).trans_le (Problem.rdim_sol_le_card_mul.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ (γ.vol_pos T i)).1 (h i)) (Nat.cast_nonneg _)))⟩

namespace Projection
variable (p : Projection S T) (ε : κ × α ≃ ν)

local notation "θ" => Pairing.left (halved R)

set_option maxHeartbeats 400000 in
theorem close_meet {V Z : ℕ → Sub S R} {l r} (h : γ.Like θ r (l + 1) V Z) (Q : ℕ → Problem T R α) {A B : Family (T.var Qbar) R ℕ}
    (hA : ∀ i, ∃ ι, Realises (A i) (p.meet (V i).val (sols (γ.un T i) ((Q i).map odds))) ι) (hB : ∀ i, ∃ ι, Realises (B i) (p.meet (Z i).val (sols (γ.un T i) ((Q i).map odds))) ι)
    {a : T.ι → ℝ} (high : ∀ k, r ≤ a k) : Close (R := R) ((nullVolumeOrder T γ).times fun i => S.volAt (γ.n i) ^ l) (axesAt (T.var Qbar) γ id)
      ⟨fun i => (A i).twist ((T.embedded Qbar).degree (γ.round a i))⟩ ⟨fun i => (B i).twist ((T.embedded Qbar).degree (γ.round a i))⟩ := by
  obtain ⟨⟨u, hu⟩, v, hv⟩ := h
  have deg {ι κ : Type} [Fintype ι] [Fintype κ] (u : Matrix ι κ R) (g) (v) (m : v ∈ rows T R (ι × α) g) : timesRows u v ∈ rows T R _ g := fun k t =>
    timesRows_apply u v k ▸ Submodule.sum_mem _ fun _ _ => Blocks.mul_mem_baseChange _ (m _ t)
  refine close_of_errors (κ := fun i => .of ((V i).ι × α)) (κ' := fun i => .of ((Z i).ι × α)) hA hB (fun i => timesRows ((u i).map θ)) (fun i => timesRows ((v i).map θ))
    (fun _ _ _ _ => by simp [timesRows_apply, Finset.sum_mul, mul_assoc]) (fun _ => deg _) (fun _ => deg _) _ fun j => ?_
  obtain ⟨C, C0, H⟩ := p.exists_spanned γ (a · + j)
  choose k sp le using H
  have key {V Z : ℕ → Sub S R} {u : ∀ i, Matrix (V i).ι (Z i).ι R}
      (h : Omega.Small r γ.filter (fun i => S.volume (γ.n i) ^ (l + 1)) fun i b => Omega.error (V i).val (Z i).val ((u i).map θ) (γ.round b i)) {g : ℕ → _} (e : γ.round (a · + j) = g) :
      (nullVolumeOrder T γ).times (fun i => S.volAt (γ.n i) ^ l) fun i => letI U := sols (γ.un T i) ((Q i).map odds)
        exc (rows T R _ (g i) ⊓ p.meet (V i).val U) ((p.meet (Z i).val U).comap (timesRows ((u i).map θ))) + rdim R ↥(rows T R _ (g i) ⊓ p.meet (V i).val U ⊓ (timesRows ((u i).map θ)).ker) := by
    subst e
    have pos (i) := pow_pos (γ.volume_pos S i) (l + 1)
    refine ⟨_, ⟨_, Order.mul _ (mul_nonneg (card α).cast_nonneg C0) ⟨_, tendsto_zero 1 (fun i => div_nonneg Omega.error_nonneg (pos i).le) fun η q =>
      (h ((a · + j) ∘ p.index) (fun _ => le_add_of_le_of_nonneg (high _) j.cast_nonneg) η q).mono fun i h => (div_le_iff₀ (pos i)).2 (by rwa [one_mul]), fun _ => le_rfl⟩, fun _ => le_rfl⟩, fun i =>
      ((sp i).error_le (by exact fun _ _ v m => (solutions_eq (γ.n i) odds (Q i)).le (Omega.mul_mem_solutions (fun _ _ _ => (commute_halves ..).symm) 1 ((solutions_eq (γ.n i) odds (Q i)).ge m))) _).trans ?_⟩
    have := γ.volume_pos S i
    have := Omega.error_nonneg (X := (V i).val) (Z := (Z i).val) (u := (u i).map θ) (g := γ.round ((a · + j) ∘ p.index) i)
    simp only [Blocks.volAt, ← Blocks.cast_volume]
    grw [p.round_index, (le_div_iff₀ (γ.volume_pos S i)).2 (le i)]
    apply le_of_eq; field_simp; ring
  exact ⟨key hu (funext (round_add γ a fun _ => j)), key hv (funext (round_add γ a fun _ => j))⟩

variable {F' : Type} [OpField F'] [Algebra Qbar F'] {γ' : Germs F' R} (ψ : γ.Hom γ')

theorem mem_lifts {B : Problem S F κ} {N : Problem T _ α} {P Q} (hP : γ.Lifts B P) (hQ : γ'.Lifts N Q) : ∀ c ∈ p.cross ε ((B.map ψ.emb).map evens) (N.map odds),
    ∃ x : ν → ℕ → R, (∀ a, γ'.HasGerm (x a) (c.2 a)) ∧ ∀ᶠ i in γ'.filter, (c.1, (x · i)) ∈ p.cross ε ((P (ψ.index i)).map evens) ((Q i).map odds) := by
  rintro _ (⟨_, ⟨_, ⟨w, m, rfl⟩, rfl⟩, a, t, rfl⟩ | ⟨_, ⟨w, m, rfl⟩, a, t, rfl⟩)
  · refine ⟨fun x i => if (ε.symm x).2 = a then evens (γ.lift (w.2 (ε.symm x).1) (ψ.index i)) else 0, fun x => ?_, (ψ.tendsto.eventually (hP.mem w m)).mono fun i m => .inl ⟨_, ⟨_, m, rfl⟩, a, t, rfl⟩⟩
    dsimp only; split_ifs; exacts [Germs.HasGerm.copy (ψ.mk_lift _) _, .zero]
  · refine ⟨fun x i => if (ε.symm x).1 = a then odds (γ'.lift (w.2 (ε.symm x).2) i) else 0, fun x => ?_, (hQ.mem w m).mono fun i m => .inr ⟨_, ⟨_, m, rfl⟩, a, t, rfl⟩⟩
    dsimp only; split_ifs; exacts [(γ'.is_lift _).copy _, .zero]

theorem like_hom {V Z : ℕ → Sub S R} {r l} (h : γ.Like θ r l V Z) : γ'.Like θ r l (V <| ψ.index ·) (Z <| ψ.index ·) := by
  refine h.imp ?_ ?_ <;> exact fun ⟨u, h⟩ => ⟨(u <| ψ.index ·), fun a l η p => (ψ.tendsto.eventually (h a l η p)).mono fun i k => by simpa only [round_hom, ψ.n_eq] using k⟩

theorem finite_tower {V : Sub S R} {n a g δ l} (h : ∀ d, Module.Finite R ↥(rows S R _ d ⊓ V.val)) : ∀ d, Module.Finite R ↥(rows S R _ d ⊓ (tower n a g δ l V).val) :=
  l.rec (finite_omega (h _) _) fun _ h => finite_omega (h _) _

theorem finite_meet {Z : Submodule R (κ → _)} {U : Submodule R (α → _)} {b} (h : ∀ d, Module.Finite R ↥(rows S R _ d ⊓ Z)) (k : Module.Finite R ↥(rows T R _ b ⊓ U)) :
    Module.Finite R ↥(rows T R _ b ⊓ p.meet Z U) := by
  obtain ⟨_, -, H⟩ := p.finite (b ·)
  obtain ⟨n, t, -, H⟩ := H 1 one_pos
  simp only [Blocks.units, ite_self, Nat.cast_one, mul_one, Int.ceil_intCast] at H
  let e : (κ → ↥(rows T R _ b ⊓ U)) →ₗ[R] κ × α → R ⊗[Qbar] T.Ring := ⟨⟨fun v x => (v x.1).1 x.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let V := Submodule.pi .univ fun _ : α × Fin n => rows S R _ (b ∘ p.index) ⊓ Z
  have : Module.Finite R V := Module.Finite.iff_fg.2 (Submodule.fg_pi fun _ => Module.Finite.iff_fg.1 (h _))
  suffices rows T R _ b ⊓ p.meet Z U = (V.comap (.pi fun j => p.column j.1 (t j.2) ∘ₗ e)).map e from this ▸ inferInstance
  refine le_antisymm (fun s m => ⟨fun i => ⟨_, fun _ t => m.1 _ t, (p.mem_meet.1 m.2).2 i⟩, fun j _ => ⟨p.column_mem m.1 _ _, (p.mem_meet.1 m.2).1 ..⟩, rfl⟩) ?_
  rintro _ ⟨v, m, rfl⟩
  refine ⟨fun x t => (v x.1).2.1 _ t, p.mem_meet.2 ⟨fun a c => ?_, (v · |>.2.2)⟩⟩
  obtain ⟨w, h⟩ := H c
  convert Z.sum_mem (t := .univ) fun j _ => Z.smul_of_tower_mem (w j) (m (a, j) trivial).2 using 1
  refine funext fun i => left_ext fun μ => ?_
  simpa only [LinearMap.pi_apply, LinearMap.comp_apply, column_apply, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, left_over] using! h _ ((mem_tens (R := R)).1 ((v i).2.1 a trivial) μ)

variable [IsHard (lin R)] [AlgClosed R]

variable (γ) in
def Multiplies (B : Problem S F κ) (z : Λ (T.var Qbar) γ) : Prop := ∃ m, ∀ {α ν : Type} [Fintype α] [DecidableEq α] [Fintype ν] (ε : κ × α ≃ ν) {b N}, γ.RegularFrom b N →
  γ.RegularFrom (b + m) (p.cross ε (B.map evens) (N.map odds)) ∧ γ.cl _ (p.cross ε (B.map evens) (N.map odds)) = z * γ.cl _ N

set_option maxHeartbeats 800000 in
theorem eventually_multiplies {D : Type} {a l} {Δ : D → ℕ → ℝ} (B : Block S γ' Prod.snd a l (Δ ·.1)) {W : Problem S F κ} {a₀} (hW : γ.RegularFrom a₀ W) :
    ∀ᶠ g in atTop, ∀ t, ∀ n > 0, ∀ W', γ.IsSmoothed S.room W (steps a g (Δ t) l) n W' → ∃ z, p.Multiplies γ' (W'.map ψ.emb) z := by
  obtain ⟨m, large, room⟩ := ((eventually_large R (S.var Qbar) (T.var Qbar) (2 * (B.c + B.a.natAbs + B.b.natAbs))
    (-(B.c + B.a.natAbs + B.b.natAbs : ℕ))).natCast_atTop.and (eventually_ge_atTop S.room)).exists
  have lW := γ.lifts_honest_of_countable hW.1
  have fW : Follows (X := S.var Qbar) γ' a₀ (W.map ψ.emb) (γ.chosenLift W <| ψ.index ·) := ⟨fun _ => lW.finite _,
    Set.forall_mem_image.2 fun c m => ⟨fun a i => γ.lift (c.2 a) (ψ.index i), fun _ => ψ.mk_lift _, ψ.tendsto.eventually (lW.mem c m)⟩,
    fun j _ => ψ.dim_map W _ ▸ ((lW.tendsto _).comp ψ.tendsto).congr fun i => .trans (by rw [ψ.n_eq]; rfl) (congrArg (· / S.volAt (γ'.n i)) (dim_rep (X := S.var Qbar) (S.units (γ'.n i)) (lW.finite _) j).symm),
    fun j l => (ψ.defect_map ..).trans (hW.2 _ fun _ => mod_cast l)⟩
  filter_upwards [((tendsto_atTop_add_const_right _ (-m : ℤ) tendsto_id).eventually (fW.hasClass ((ψ.isCycle_map _).2 (isCycle hW)))).natCast_atTop] with g hA t n n0 W' sm
  obtain ⟨K, hc, hK⟩ := p.exists_complexes (γ := γ') (a := a) (l := l) (δ := Δ t) ⟨B.comap (t, ·), (B.left ⟨t, ·⟩), (B.right ⟨t, ·⟩)⟩
  rw [← hc.1, ← hc.2] at large
  obtain ⟨k, has⟩ := K.exists_has large
  have reg := K.regular ℕ large
  generalize Δ t = δ at sm hK
  let A := (reps (S.var Qbar) γ' (γ.chosenLift W <| ψ.index ·)).twist (axesAt _ γ' id) (g + -m)
  have st : Steady γ' A 1 := steady_reps (fun _ => lW.finite _) _
  refine ⟨(n : ℝ)⁻¹ • Λ.app k (ray _ γ' m * (ray _ γ' (g + -m) * γ'.cl _ (W.map ψ.emb))), m, fun {α ν} _ _ _ ε b N hN => ?_⟩
  have : DecidableEq ν := Classical.decEq ν
  have lB := γ.lifts_honest_of_countable sm.regular.1
  have lN := γ'.lifts_honest_of_countable hN.1
  let Q (i) := p.cross ε ((γ.chosenLift W' (ψ.index i)).map evens) ((γ'.chosenLift N i).map odds)
  have fin (i) : (Q i).Finite := p.finite_cross ε ((lB.finite (ψ.index i)).image _) ((lN.finite i).image _)
  let ι (i) := Jets.Idx.of (Fin (n * S.volume (γ'.n i) ^ (l + 1)))
  have hι (i) : (card (ι i) : ℝ) = S.volAt (γ'.n i) ^ (l + 1) * n := by simp [ι, S.cast_volume, Blocks.volAt, mul_comm]
  let tw (M : Family (T.var Qbar) R ℕ) (d : T.ι → ℝ) : Family (T.var Qbar) R ℕ := ⟨fun i => (M i).twist ((T.embedded Qbar).degree (γ'.round d i))⟩
  let o := (nullVolumeOrder T γ').times fun i => S.volAt (γ'.n i) ^ (l + 1)
  have key (d : T.ι → ℝ) (high : ∀ k, b ≤ d k) : letI P := K.product id m A (tw (reps _ γ' (γ'.chosenLift N)) d)
      P.RegularFrom o 0 (axesAt _ γ' id) ∧ Close o (axesAt _ γ' id) P ((tw (reps _ γ' Q) (d · + m)).pow ι) := by
    have T' := tendsto_twist lN.finite lN.tame d
    have r := reg ((nullVolumeOrder T γ').times fun i => (1 : ℕ → ℝ) i * S.volAt (γ'.n i)) id A (tw (reps _ γ' (γ'.chosenLift N)) d) fun s p t q => by
      lift t to ℕ using q
      exact ⟨Complexes.defect_mul id hA absorbs (bdd_of (T' t).1) p, Complexes.mul_dim id st ((nul_iff_tendsto fun _ => defect_nonneg ..).2
        (hN.2 (d · + t) (fun k => le_add_of_le_of_nonneg (high k) t.cast_nonneg) ▸ (T' t).2)) (fun _ => defect_nonneg ..) p⟩
    rw [Order.times_times (N := (fun i => S.volAt (γ'.n i) ^ l) ∘ id) _ fun i => (K.pos i).le, show Order.times _ _ = o from congrArg _ (funext fun i => by simp [pow_succ])] at r
    choose Z κ real using fun i => (p.stable_meet (show Stable (tower (γ'.n i) a g δ l (.of (γ'.n i) θ (γ.chosenLift W (ψ.index i)))).val by cases l <;> exact stable_omega _ _ _)
      (stable_sols (γ'.un T i) ((γ'.chosenLift N i).map odds))).exists_realises (T.var Qbar)
    have this (i) : Spaced (Z i) := (real i).spaced fun h => p.finite_meet (finite_tower fun d => by erw [Omega.rows_inf]; exact finite_sol _ ((lW.finite _).image _) d) (finite_sol _ ((lN.finite i).image _) h)
    choose u hu using fun i => by
      have : ∃ b, (halved R).Boxes _ _ (Complexes.boxAt γ' m i (A i) (tw (reps _ γ' (γ'.chosenLift N)) d i)) b := ⟨_, boxes ..⟩
      rw [twist_twist _ (c := (S.embedded Qbar).degree (S.degree (γ'.n i) g)) (by rw [← add_smul, degree_eq]; exact congrArg (· • _) (by omega)),
        twist_twist _ (a := (T.embedded Qbar).degree (γ'.round d i)) (b := (m : ℤ) • (axesAt (T.var Qbar) γ' id i).deg)
          (c := (T.embedded Qbar).degree (γ'.round (d · + m) i)) ((add_comm ..).trans (round_add γ' d (fun _ => m) i).symm)] at this
      exact p.exists_hom (γ := γ') (V' := .of (γ'.n i) θ (γ.chosenLift W (ψ.index i))) (realises_rep _ _ (lW.finite (ψ.index i))).choose_spec (realises_rep _ _ (lN.finite i)).choose_spec
        (by simpa only [solutions_eq] using! extends_sols θ _ (lW.finite (ψ.index i)) _) (extends_sols (halved R).right _ (lN.finite i)) this.choose_spec (real i) K (hK i)
    have like := like_hom ψ (sm.built.like θ)
    simp only [Germs.smoothed, ← ψ.n_eq] at like
    rw [show (steps a g δ l).length = l + 1 from l.rec rfl fun _ => congrArg (· + 1)] at like
    refine ⟨r.1, .trans (B := tw ⟨Z⟩ (d · + m)) (.of u (fun j q => o.le (r.2 j q).1 fun i => ?_) fun j q => o.le (r.2 j q).2 fun i => ?_)
      (p.close_meet like (γ'.chosenLift N) (A := (reps _ γ' Q).pow ι) (B := ⟨Z⟩) (fun i => ?_) (⟨_, real ·⟩) fun k => le_add_of_nonneg_of_le (b.cast_nonneg.trans (high k)) (mod_cast room)).symm⟩
    · rw [dim_ker, dim_ker, (hu i _).1, lrank_step, dim_push]; rfl
    · rw [dim_coker, (hu i _).1]; exact sub_le_sub_right (hu i _).2 _
    refine realises_comp ((realises_rep _ _ (fin i)).choose_spec.pow (V := ⟨.of ν, _⟩) _).choose_spec
      ⟨fun x => (ε (x.1.1, x.2), x.1.2), fun x => (((ε.symm x.1).1, x.2), (ε.symm x.1).2), fun _ => by simp, fun _ => by simp⟩ fun v => ?_
    refine (Submodule.mem_iInf _).trans ((forall_congr' fun _ => p.mem_cross ε (γ'.pos i)).trans ?_)
    simp only [Submodule.mem_iInf, Submodule.mem_comap, mem_meet, solutions_eq]
    exact ⟨fun h => ⟨fun a c j => (h j).1 a c, fun x => (h x.2).2 x.1⟩, fun h j => ⟨fun a c => h.1 a c j, fun k => h.2 (k, j)⟩⟩
  have TQ := tendsto_twist (γ := γ') fin (p.tendsto_cross ε ψ lB lN)
  have rQ : γ'.RegularFrom (b + m) (p.cross ε ((W'.map ψ.emb).map evens) (N.map odds)) := by
    refine ⟨p.countable_cross ε ((sm.regular.1.image _).image _) (hN.1.image _), fun d high => ?_⟩
    obtain ⟨r, c⟩ := key (d · - m) fun k => le_sub_iff_add_le.2 (mod_cast high k)
    simp only [sub_add_cancel] at c
    obtain ⟨f, h, le⟩ := c.2.1 r 0 le_rfl
    simpa using tendsto_nhds_unique (TQ d 0).2 <| (nul_iff_tendsto fun _ => defect_nonneg ..).1 <| Order.le _ h fun i => le_of_mul_le_mul_left
      (((le_defect_pow ..).trans (le i)).trans' (mul_le_mul_of_nonneg_right (hι i ▸ le_mul_of_one_le_right (pow_pos (γ'.volAt_pos S i) _).le (mod_cast n0)) (defect_nonneg ..))) (pow_pos (γ'.volAt_pos S i) _)
  have fN : Follows (X := T.var Qbar) γ' b N (γ'.chosenLift N) := ⟨lN.finite, fun c m => ⟨_, fun _ => γ'.is_lift _, lN.mem c m⟩,
    fun j _ => (lN.tendsto _).congr fun i => congrArg (· / _) (dim_rep _ (lN.finite i) j).symm, fun j l => hN.2 _ fun _ => mod_cast l⟩
  have fQ : Follows (X := T.var Qbar) γ' (b + m : ℕ) _ Q := ⟨fin, p.mem_lifts ε ψ lB lN,
    fun j _ => (p.tendsto_cross ε ψ lB lN (Problem.tame_size _)).congr fun i => congrArg (· / _) (dim_rep _ (fin i) j).symm, fun j l => rQ.2 _ fun _ => mod_cast l⟩
  obtain ⟨j, ⟨cN, cQ⟩, lj⟩ := ((Eventually.and (fN.hasClass (isCycle hN)) ((tendsto_atTop_add_const_right _ (m : ℤ) tendsto_id).eventually (fQ.hasClass (isCycle rQ)))).and (eventually_ge_atTop (b : ℤ))).exists
  rw [twist_round] at cN cQ
  rw [Int.cast_add] at cQ
  have cP := has_smul (v := fun i => S.volAt (γ'.n i) ^ (l + 1)) (has _ _ _ _ _ _ hA st cN) one_pos fun i => by simp [pow_succ]
  have := (cP.hasClass.near (key _ fun _ => mod_cast lj).2.1).unique (has_smul (cQ.pow ι fun i => hι i ▸ mul_pos (pow_pos (γ'.volAt_pos S i) _) (Nat.cast_pos.2 n0))
    (Nat.cast_pos.2 n0) fun i => (mul_one _).trans (hι i)).hasClass
  rw [one_smul, Λ.box_def, ← mul_assoc, mul_comm _ (Λ.pull _ _), Λ.push_pull_mul, mul_comm _ (Λ.push _ _), ← Λ.app_def, ray_ray (X := T.var Qbar), add_comm _ j, ← inv_smul_eq_iff₀ (by positivity), ← smul_mul_assoc, mul_left_comm _ (ray (T.var Qbar) γ' _)] at this
  exact ⟨rQ, ((IsUnit.of_mul_eq_one_right (ray (T.var Qbar) γ' (-(j + m))) (by simpa only [mul_one, neg_add_cancel, ray_zero] using ray_ray (-(j + m)) (j + m) (1 : Λ (T.var Qbar) γ')) :
    IsUnit (ray (T.var Qbar) γ' (j + m))).mul_left_cancel this).symm⟩

end Projection
end GaussianVarieties.Product
