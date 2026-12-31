import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.StarRanks

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Stars

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι I J E : Type} [MulAction G P] [Fintype ι] [Fintype I] [Fintype J] [Fintype E]
  {S : Variety Ω G P} {R : Set Site} {X Y : Ω.Sub Unit} {U V : Tuple Ω G P ι} {w : ι → Width}

variable (S R U w) in
structure Fresh : Prop where
  off : Disjoint R U.sites
  mem (i) : U.frame i ∈ S.frames
  width (i) : (U.frame i).width = w i

theorem Fresh.mono {Q} (h : Fresh S R U w) (l : Q ⊆ R) : Fresh S Q U w := { h with off := h.off.mono_left l }

variable (S) in
theorem exists_fresh (c : R.Countable) (p : ∀ i, (w i).Pos) : ∃ U, Fresh S R U w := (S.exists_tuple c p).imp fun _ h => ⟨h.2.2, h.1, h.2.1⟩

variable [IsRich Ω] [S.Smooth]

theorem excess_pow_div_unit_eq (h : Frame.AreCopies U.frame V.frame R) {κ : Type} [Finite κ] {A A' N N' : Ω.Sub κ} (a : Frame.Same U.frame V.frame R A A')
    (n : Frame.Same U.frame V.frame R N N') : exc (A' ⊓ V.space.pow κ) N' / V.unit = exc (A ⊓ U.space.pow κ) N / U.unit := h.excess_inf_joint_div_eq a n

namespace StarFamily
variable [Tight S] (B : StarFamily ι J S) (s : Finset J) {Λ : Type*} {l : Filter Λ} {α : Λ → J → ι → Cell G} (thin : ∀ j i, Tendsto (α · j i) l G.thin)
  (c : R.Countable) (off : ∀ j, Disjoint R (B.T j).sites) {v v' : E → Option J}

variable (v) in
def Bears (p : Probe ι E R S) : Prop := ∀ e, (∀ i, S.bound • (p.ψ e i).peak ≤ ((B.T (v e)).frame i).width) ∧ ∀ j ∈ v e, j ∈ s

include thin c off

theorem tendsto_chains (u : Fresh S R U (B.width s)) {p : I → Probe ι E R S} (b : ∀ a, B.Bears s v (p a)) {A : Ω.Sub (I × Unit)} {N : I → Ω.Sub Unit}
    (a : On R A) (n : ∀ a, On R (N a)) :
    Tendsto (fun x => exc (A ⊓ (B.top s).pow _) (.pi fun a => (p a).rel (N a) (B.T <| v ·) ⊔ B.starDiagonals s (α x)) / B.unit s (α x)) l
      (𝓝 (exc (A ⊓ U.space.pow _) (.pi fun a => (p a).rel (N a) fun _ => U) / U.unit)) := by
  classical
  obtain ⟨H, d, room⟩ := B.exists_rooms c off
  set r := exc (A ⊓ U.space.pow _) (.pi fun a => (p a).rel (N a) fun _ => U) / U.unit
  have r0 : 0 ≤ r := div_nonneg (exc_nonneg ..) U.unit_pos.le
  let V (i) := G.vol (B.width s i)
  have V0 (i) : 0 < V i := G.vol_pos (u.width i ▸ Frame.width_pos _)
  let δ (ε : ℝ) := ∑ e : E × ι, ε * ∏ j ∈ univ.erase e.2, ((1 + ε) * V j)
  let err (ε : ℝ) := Fintype.card I * (δ ε + (∏ i, V i - ∏ i, (V i - ε))) + rk A * (∏ i, ((1 + ε) * V i) - ∏ i, (V i - ε))
  refine Metric.tendsto_nhds.2 fun η pos => ?_
  have hi : Tendsto err (𝓝 0) (𝓝 0) := Continuous.tendsto' (by unfold err δ; fun_prop) _ _ (by simp [err, δ])
  obtain ⟨ε, e0, e1, hi⟩ := ((eventually_all.2 fun i => eventually_le_nhds (V0 i)).and (hi.eventually_lt_const pos)).exists_gt
  have sub (a e i) := (Tuple.subset_sites _ i).trans ((p a).sites e)
  filter_upwards [B.thin_pos s thin, eventually_all.2 (B.thin_star s · thin), eventually_all.2 (B.eventually_exc_topAt_le s · thin e0),
    eventually_all.2 fun i => B.thin_frame s i thin c (room i) (v := fun e : I × E => v e.2)
      (fun e => ⟨⟨(p e.1).fits e.2 i, sub _ _ _⟩, (b e.1 e.2).1 i, (b e.1 e.2).2⟩) e0] with x u0 star size h
  choose W sites h using h
  have le (i) := (h i).le
  have unit (i) : (W i).unit = B.unitAt s (α x) i := (h i).unit
  replace star (i) := (star i).1.le
  let W' : Tuple Ω G P ι := ⟨W, fun i j n => (d n).mono (sites i) (sites j)⟩
  have o (i) := B.on_at s (α x) i (room i).subset
  have far (i) := (room i).off
  have copy := excess_pow_div_unit_eq (V := W') (areCopies c u.off (Set.disjoint_iUnion_right.2 fun i => (far i).mono_right (sites i))
    fun i => ⟨u.mem i, (h i).mem, (h i).width.trans (u.width i).symm⟩) (.const a) (.pi fun a => (p a).same (n a) U W')
  have rank (i) : rk (W i).space = V i * B.unitAt s (α x) i := by rw [Frame.rk_space, (h i).width, unit, mul_comm]; rfl
  have edge {i} {X Y} (a : On (H i ∪ R) X) (b : On (H i ∪ R) Y) (h : exc (B.topAt s i ⊓ X) (Y ⊔ B.starRelationsAt s (α x) i) ≤ ε * B.unitAt s (α x) i) :
      exc (B.top s ⊓ X) (Y ⊔ B.starDiagonals s (α x)) ≤ (ε * ∏ j ∈ univ.erase i, ((1 + ε) * V j)) * B.unit s (α x) := by
    rw [top_eq, ties_eq_sup_starRelationsAt, excess_one_factor d far o a b, StarFamily.unit, ← mul_prod_erase _ _ (mem_univ i), mul_mul_mul_comm, ← prod_mul_distrib]
    exact mul_le_mul h (prod_le_prod₀ (fun _ _ => exc_nonneg ..) fun j _ => size j) (prod_nonneg fun _ _ => exc_nonneg ..) (mul_nonneg e0.le (star i))
  have onT (a e i) := on_D (ψ := (p a).ψ e i) (((B.subset_sitesAt i (v e)).trans (room i).subset).trans Set.subset_union_left) ((sub a e i).trans Set.subset_union_right)
  have onW (a e i) := on_D (ψ := (p a).ψ e i) ((sites i).trans Set.subset_union_left) ((sub a e i).trans Set.subset_union_right)
  have plain {t : ι → Ω.Sub Unit} (o : ∀ i, On (H i) (t i)) (l : ∀ i, (W i).space ≤ t i) (a) (e : E × ι) :
      Plain ⟨t, H, o, d⟩ ((W e.2).D (((p a).Z e.1).frame e.2) ((p a).ψ e.1 e.2)) := .of fun i => (eq_or_ne e.2 i).imp
    (fun h : e.2 = i => h ▸ (Frame.D_le_left ..).trans (l _)) fun n => On.mono (onW ..) ((d n).union_left (far i)).subset_compl_right
  have onU (i) := On.mono (W i).on_space (sites i)
  have key := abs_excess_sub_le₆ (δ := δ ε * B.unit s (α x)) d far o (fun i => ⟨onU i, le i⟩) a (W := fun a => (p a).rel (N a) (B.T <| v ·))
    (W' := fun a => (p a).rel (N a) fun _ => W')
    (fun a => by rw [Probe.rel_eq]; exact ((Plain.off (T := ⟨_, H, onU, d⟩) (n a) far).sup (.finsetSup fun e _ => plain onU (fun _ => le_rfl) a e))) fun a => by
      simp only [Probe.rel_eq, δ, sum_mul, ← top_eq, ← ties_eq_sup_starRelationsAt]
      have zero {Z : Ω.Sub Unit} : exc (B.top s ⊓ N a) (N a ⊔ Z ⊔ B.starDiagonals s (α x)) = 0 := excess_eq_zero₂.2 (by order)
      constructor
      · grw [(B.cuts s).exc_inf_sup_le_add_sum (B.plain_off off (n a)) (fun e => B.plain_D _ off (sub _ _ _) ..) (B.plain_starDiagonals ..) le_sup_right, zero, zero_add]
        exact sum_le_sum fun e m => (excess_mono₃ le_rfl (sup_le_sup_right (le_sup_of_le_right (le_sup_of_le m le_rfl)) _)).trans <|
          edge (onT a e.1 e.2) (onW a e.1 e.2) (unit _ ▸ (h e.2).into (a, e.1))
      have cuts : Cuts ⟨_, H, (o · |>.1), d⟩ (B.top s) := B.top_eq s ▸ .finsetInf fun i _ => .frame ⟨_, H, (o · |>.1), d⟩ i
      have p := plain (o · |>.1) le a; have q := Plain.off (T := ⟨_, H, (o · |>.1), d⟩) (n a) far
      have cut := (q.sup (.finsetSup (s := univ) fun e _ => p e)).inf_sup_le (o · |>.2) univ
      rw [← top_eq, ← ties_eq_sup_starRelationsAt] at cut
      grw [excess_mono₃ (le_inf inf_le_left cut) le_rfl, cuts.exc_inf_sup_le_add_sum q p (.finsetSup fun i _ => .inner (o i).2)
        (le_sup_of_le_right (B.ties_eq_sup_starRelationsAt .. ▸ sup_mono_fun fun _ _ => inf_le_right)), zero, zero_add]
      exact sum_le_sum fun e m => (excess_mono₃ le_rfl (sup_le_sup_right (le_sup_of_le_right (le_sup_of_le m le_rfl)) _)).trans <|
        edge (onW a e.1 e.2) (onT a e.1 e.2) ((excess_mono₃ inf_le_right le_rfl).trans (unit _ ▸ (h e.2).onto (a, e.1)))
  have big := prod_le_prod₀ (s := univ) (fun _ _ => exc_nonneg ..) fun j _ => size j
  have small : ∏ i, ((V i - ε) * B.unitAt s (α x) i) ≤ ∏ i, exc (W i).space (B.starRelationsAt s (α x) i) :=
    prod_le_prod₀ (fun i _ => mul_nonneg (sub_nonneg.2 (e1 i)) (star i)) fun i _ => by
      rw [excess_eq_rank_sub_rank_inf₂, rank, sub_mul]; exact sub_le_sub_left (unit _ ▸ (h i).rk_le) _
  rw [prod_congr rfl fun i _ => rank i] at key
  rw [prod_mul_distrib, ← StarFamily.unit] at key big small
  rw [← top_eq, ← ties_eq_sup_starRelationsAt, show exc (A ⊓ (univ.inf fun i => (W i).space).pow _) _ = r * _ from (div_eq_iff W'.unit_pos.ne').1 copy,
    show W'.unit = B.unit s (α x) from prod_congr rfl fun i _ => unit i] at key
  rw [Real.dist_eq, div_sub' u0.ne', abs_div, abs_of_pos u0, div_lt_iff₀ u0, mul_comm]
  unfold err at hi
  linarith [mul_lt_mul_of_pos_right hi u0, mul_le_mul_of_nonneg_left (sub_le_sub big small) (rk_nonneg A),
    mul_le_mul_of_nonneg_left small (Fintype.card I).cast_nonneg]

variable {p : Probe ι E R S}

theorem tendsto_excess₂ (u : Fresh S R U (B.width s)) (b : B.Bears s v p) (x : On R X) (y : On R Y) :
    Tendsto (fun x => exc (X ⊓ B.top s) (p.rel Y (B.T <| v ·) ⊔ B.starDiagonals s (α x)) / B.unit s (α x)) l (𝓝 (exc (X ⊓ U.space) (p.rel Y fun _ => U) / U.unit)) := by
  have e (N : Ω.Sub Unit) : N.pow (Unit × Unit) = .pi fun _ => N := by ext; simp only [Lin.Sub.mem_pow, Lin.Sub.mem_pi, Prod.forall, Unique.forall_iff]
  simpa only [e, ← pi_inf, excess_pi₂, Fintype.sum_unique] using B.tendsto_chains (I := Unit) s thin c off u (fun _ => b) (Class.pi _ fun _ => x) fun _ => y

theorem tendsto_slide (b : B.Bears s v p) (b' : B.Bears s v' p) (y : On R Y) :
    Tendsto (fun x => exc (B.top s ⊓ (p.rel Y (B.T <| v ·) ⊔ B.starDiagonals s (α x))) (p.rel Y (B.T <| v' ·) ⊔ B.starDiagonals s (α x)) / B.unit s (α x)) l (𝓝 0) := by
  obtain ⟨U, u⟩ := exists_fresh S c (w := B.width s) fun _ => (Frame.width_pos _).add (sum_nonneg fun _ _ => (Frame.width_pos _).le)
  let q : Probe ι (Bool × E) R S := ⟨(p.Z ·.2), (p.ψ ·.2), (p.fits ·.2), (p.sites ·.2)⟩
  have e (V) : q.rel Y V = p.rel Y (V ⟨true, ·⟩) ⊔ p.rel Y (V ⟨false, ·⟩) := by
    rw [Probe.rel, ← univ_product_univ, sup_product_left]; simp [q, Probe.rel, ← sup_sup_distrib_left]
  have := (B.tendsto_excess₂ s thin c off u b' (Class.top _) y).sub
    (B.tendsto_excess₂ s thin c off u (p := q) (v := fun e => cond e.1 v' v e.2) (by rintro ⟨_ | _, e⟩; exacts [b e, b' e]) (Class.top _) y)
  simp only [e, top_inf_eq, sup_idem, sub_self, ← sub_div, cond, sup_sup_distrib_right (p.rel ..) (p.rel ..) (B.starDiagonals ..), excess_sub_excess_sup] at this
  exact squeeze_zero' ((B.thin_pos s thin).mono fun _ h => div_nonneg (exc_nonneg ..) h.le) ((B.thin_pos s thin).mono fun _ h =>
    div_le_div_of_nonneg_right (excess_mono₃ (inf_le_inf_left _ le_sup_right) le_rfl) h.le) this

end StarFamily
end SteinbergForms.Minors.Modules
