import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.Bezout
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Line
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.SeparatedOrbits

noncomputable section
namespace RankTwoForms.Points.Far.Chart
open GaussianFoundations Maass Lattices Planes Filter Topology Finset RankTwoForms.Integers.Orbits
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I] {κ 𝔸 : Type} [Finite κ] [Zero 𝔸]
  {A : F.Pt → F.K.Sub Unit} {B : Bounds} {o : 𝔸 → F.I → Qbar} {m σ σ' : ℝ} (P : F.Chart)

theorem isPoly_integral_snd {f} (p : IsPoly Adm f) : IsPoly F.Integral fun i : F.scale => f i.2 :=
  ⟨p.short.elim fun c h => ((Width.Linear.short (Q := F.low)).mul c).mono (eventually_along.2 (.of_forall fun _ => h)), fun n =>
    F.entries_integral_snd (a := fun i => Matrix.of fun (k : ℕ) (_ : Unit) => (f i).coeff k)
      (fun _ h => have ⟨n, h⟩ := h.choice; SumClosed.congr (p.coeffs n) (h.mono fun _ h => h.choose_spec)) (.of_forall fun i => ⟨n i, (), rfl⟩)⟩

theorem agrees : P.Agrees P.line := ⟨P.sites_line, fun _ => P.kernel_line _, fun _ _ _ _ => P.oper_line _⟩

theorem origins : F.Origins P.origin := ⟨by ext; simp [origin], fun α => (P.over_origin α).2.1, fun _ _ n => by
  simpa using! F.apart_origin (c := -P.c) (by simpa using P.unit) n⟩

abbrev points : Row ℕ P.low := P.row P.c P.unit

variable (A) in
abbrev jets (m : ℕ) (g : G) : F.K.Res.Sub (Fin m) := P.points.jets _ (fun k => A (F.fixed g k)) m

theorem points_pt (k i) : P.points.pt k i = k * intEmb (F.p i.1).gen / P.c i.1 := P.row_pt ..

theorem jets_shift {α β : Type} [Infinite β] {x : Row α P.low} {y : Row β P.low} {A A' w w'} (f : β ↪ α) (s : FldInt) (c : P.Collision w 0 A x) (c' : P.Collision w' 0 A' y)
    (a : ∀ k, A' k = A (f k)) (eq : ∀ k i, w (f k) i = w' k i + intEmb (s * (F.p i).gen)) (j : x.HasJets A σ) (j' : y.HasJets A' σ') (z : 0 ≤ m) (l : m ≤ Nat.card κ) :
    y.jets κ A' m = x.jets κ A m := by
  obtain rfl : A' = A ∘ f := funext a
  have := Infinite.of_injective f f.injective
  have e (D : β →₀ ℝ) : mass (D.embDomain f) = mass D := by simp only [mass, Finsupp.support_embDomain, sum_map, Finsupp.embDomain_apply_self]
  have all {p : ℝ → Prop} {D : β →₀ ℝ} (z : p 0) (h : ∀ k, p (D k)) (k) : p (D.embDomain f k) := by rw [Finsupp.embDomain_apply]; split; exacts [h _, z]
  have t : Tendsto (Finsupp.embDomain f) (heavy β) (heavy α) := fun s h => eventually_fineOrdersLargeMass_iff.2 <| (eventually_fineOrdersLargeMass_iff.1 h).mono fun M h =>
    eventually_fine.2 <| (eventually_fine.1 h).mono fun ε h D t m => h _ (all ⟨le_rfl, (t (Classical.arbitrary _)).1.trans (t _).2⟩ t) ((e D).trans m)
  refine tendsto_nhds_unique_of_eventuallyEq (j'.tendsto z l) ((j.tendsto z l).comp t) ((Row.eventually_le_half_mass β 0).mono fun D ⟨p, _, a⟩ => ?_)
  obtain ⟨n, k⟩ := exists_nat_ge (mass D + 1)
  rw [← Nat.card_fin n] at k
  have p' : 0 ≤ D.embDomain f := all (p := (0 ≤ ·)) le_rfl p
  have u := isArc (F := F) 0 Angle.jordan_univ
  simp only [Function.comp_apply, e]
  rw [Row.window_eq (κ := Fin n) _ p (by linarith) j'.on a z l, Row.window_eq (κ := Fin n) _ p' (by linarith [e D]) j.on a z l,
    ← (Collision.mk c'.int c'.pt c'.on p).red_collision (u.add fun i => s * (F.p i).gen) k, ← (Collision.mk c.int c.pt c.on p').red_collision u (by rwa [e])]
  simp only [Polys.collision, Finsupp.support_embDomain, inf_map, Function.comp_def, Finsupp.embDomain_apply_self]
  congr! 6 with k; ext1 i
  simp only [modulus, equation, prod_map, eq, addRightEmbedding_apply, map_add]; congr! 2; ring

variable {P} (h : P.System A B)
include h

theorem hasJets (g) : P.points.HasJets (fun k => A (F.fixed g k)) (rank A g) := by simpa using (circle h P.points_pt g).hasJets 0

theorem jets_lower_int (m g) (s : FldInt) : P.jets A m (g * slide (s : Adele)) = P.jets A m g := by
  let S : Set FldInt := Set.range Nat.cast ∪ Set.range fun k : ℕ => k + s
  have : Infinite S := ((Set.infinite_range_of_injective Nat.cast_injective).mono Set.subset_union_left).to_subtype
  let w (k : FldInt) (i) := intEmb k * intEmb (F.p i).gen
  let x : Row S P.low := P.rowAt P.c P.unit (intEmb ·.1) (intEmb_injective.comp Subtype.val_injective)
  have c : P.Collision (w ·.1) 0 (fun k => A (F.dir g (w k.1))) x :=
    ⟨fun _ => mul_mem (F.const_mem _) F.gen_mem, fun k i => by rw [P.rowAt_pt, inv_mul_eq_div], fun _ => system_off h _, le_rfl⟩
  have e (g) (s : FldInt) (k : ℕ) : A (F.fixed (g * slide (s : Adele)) k) = A (F.dir g (w (k + s))) := by
    rw [← h.slides g _ (j := fun i => s * (F.p i).gen) (by simp [mul_assoc])]; simp [w, add_mul]
  have t (θ) (s : FldInt) {U} (u : U ∈ 𝓝 (1 - rank A g)) : {k : ℕ | rk (A (F.dir (g * slide θ) (w (k + s)))) ∉ U}.Finite := by
    simpa only [e] using eventually_cofinite.1 ((h.tendsto_rk (g * slide θ) s).eventually_mem ((rank_lower h g θ).symm ▸ u))
  have j := (c.circle (g := g) h fun θ U u => (((t θ 0 u).image Nat.cast).union ((t θ s u).image fun k : ℕ => k + s) |>.preimage Subtype.val_injective.injOn).subset <| by
    rintro ⟨_, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ n; exacts [.inl ⟨k, by simpa using! n, rfl⟩, .inr ⟨k, n, rfl⟩]).hasJets 0
  have k (s : FldInt) (i : ∀ k : ℕ, k + s ∈ S) : P.jets A m (g * slide (s : Adele)) = x.jets _ (fun k => A (F.dir g (w k.1))) m := by
    unfold onLeaf at j; rw [slide_zero, mul_one] at j
    obtain ⟨f, hf⟩ : ∃ f : ℕ ↪ S, ∀ k, (f k).1 = k + s := ⟨⟨fun k => ⟨_, i k⟩, fun _ => by simp⟩, fun _ => rfl⟩
    exact P.jets_shift f s c (collision_fixed h P.points_pt le_rfl _) (fun k => by rw [hf, e]) (by simp [w, hf, add_mul]) j (hasJets h _) m.cast_nonneg (by simp)
  simpa using (k s fun k => .inr ⟨k, rfl⟩).trans (k 0 (by simp [S])).symm

theorem mul_mem_jets {f} {m : ℕ} {g : G} {y : Fin m → F.K.Res.M} (p : IsPoly Adm f) (i : y ∈ P.jets A m g) : P.line.mul (Fin m) f y ∈ P.jets A m g := by
  have := (hasJets h g).isIdeal (κ := Fin m) m.cast_nonneg (by simp) (isPoly_integral_snd p) y i
  rw [Acts.mul] at this ⊢
  rw [P.oper_line]; exact this

theorem excess_top_jets_sup_kernel_eq_mul_rank {m : ℕ} {a : ℝ} (g) (i : a ∈ Set.Icc (0 : ℝ) m) : exc ⊤ (P.jets A m g ⊔ P.line.kernel (Fin m) m 0 a) = a * rank A g := by
  rw [P.kernel_line, Acts.kernel, Acts.polys_eq_top _ (by simp), top_inf_eq, mul_comm a, ← (hasJets h g).count_jets (κ := Fin m) m.cast_nonneg (by simp) i.1 i.2, Acts.count, Acts.deep]

theorem cut_jets {m m' : ℕ} (g) (l : m ≤ m') : (P.line.oper (Fin m') (Fin m) fun _ p => p).image (P.jets A m' g) ≤ P.jets A m g := by
  have l : (m : ℝ) ≤ m' := mod_cast l
  rw [Lin.Map.image_le_iff, P.oper_line, (hasJets h g).preimage_jets (κ := Fin m') (κ' := Fin m) m.cast_nonneg (by rwa [Nat.card_fin]) (by simp),
    ← (hasJets h g).sup_deep (κ := Fin m') m'.cast_nonneg (by simp) m.cast_nonneg l]
  exact le_sup_left

theorem isSystem (O : F.Origins o) (g) : (P.cover P.agrees O).IsSystem (fun θ a => ValuedField.red (A (F.dir (g * slide θ) (o a))))
    (fun m θ => P.jets A m (g * slide θ)) (rank A g) B.b where
  nonneg := B.b_nonneg
  sites := h.on.imp fun _ h => ⟨h.1, h.2.1, fun _ _ => Galois.Point.on _ (h.2.2 _)⟩
  tendsto_rk θ := by simpa only [Spec.rk_eq, rank_lower h] using h.tendsto_orbits (g * slide θ) O.int O.apart
  near _ p := (system_near h g p).imp fun _ => And.imp_right fun h _ _ l _ => (Spec.dist_le ..).trans (h _ _ l _)
  bezout v M φ := by simpa only [onLeaf, rank_lower h, mul_assoc, ← slide_add, add_comm φ] using bezout_jets P.agrees O h P.points_pt (g * slide φ) v M
  pure m θ := pure_jets P.agrees O h P.points_pt (g * slide θ) m
  ideal p _ _ _ := mul_mem_jets h p
  continuous m := (circle h P.points_pt g).continuous_jets m.cast_nonneg (by simp)
  periodic m k θ := by simp only [slide_add, ← mul_assoc, jets_lower_int h]
  free _ θ _ i := by rw [excess_top_jets_sup_kernel_eq_mul_rank h _ i, rank_lower h]
  cut _ := cut_jets h _

theorem continuous_jets (m) : Continuous (P.jets A m) := continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun η p => by
  obtain ⟨ω, p, l⟩ := exists_pos_mul_lt p (8 * m)
  filter_upwards [(continuous_mul_const g⁻¹).tendsto' g 1 (by simp) (B.moves_mem p)] with g' i
  exact ((hasJets h g').dist_le m.cast_nonneg (by simp) (hasJets h g) fun _ => by simpa using h.near g _ p i).trans_lt l

end RankTwoForms.Points.Far.Chart
