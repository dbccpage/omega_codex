import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GenericPoints
noncomputable section
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {k : SubField Ω} {l : Filter P} {small : Set (Profile G)} {T T' : Frame Ω G P} {ψ : Profile G}

def Cellwise (p : Profile G → Prop) : Prop := ∀ᶠ α : Profile G in thin G, ∀ g : G, p (α.about g)

namespace Cellwise
variable {p q : Profile G → Prop}

theorem imp (h : Cellwise p) (i : ∀ ψ, p ψ → q ψ) : Cellwise q := Eventually.mono h fun _ a g => i _ (a g)

theorem translate (h : Cellwise p) (u : G) : Cellwise fun ψ => p (u • ψ) := by
  obtain ⟨V, v, δ, d, h⟩ := eventually_thin.1 h
  refine eventually_thin.2 ⟨_, (Continuous.tendsto' (f := fun g : G => u * g * u⁻¹) (by fun_prop) 1 1 (by simp)) v, δ, d, fun α z s b g => ?_⟩
  convert h ((u • α).about u⁻¹) (by simpa [← Divisor.peak_pos] using z) (fun x m => ?_) (by simp [b]) (u * g) using 1
  · ext; simp [mul_assoc]
  · simpa [mul_assoc] using s (a := u⁻¹ * (x * u)) (by simpa using m)

theorem right (h : Cellwise p) : ∀ᶠ α in thin G, ∀ A B, InGraphs α A B → A ≠ 0 → B ≠ 0 → p B := by
  obtain ⟨V, v, δ, d, h⟩ := eventually_thin.1 h
  filter_upwards [thin_support v, thin_le d] with α s b A B i a z
  obtain ⟨u, a⟩ : ∃ u, 0 < A u := by simpa [Divisor.peak_le] using (Divisor.peak_pos.2 a).not_ge
  have l : B.about u⁻¹ ≤ α := Divisor.le_def.2 fun x => by
    obtain e | e := (B.nonneg (x * u)).eq_or_lt'
    · simp [e]
    · simpa using (le_add_of_nonneg_left a.le).trans (i _ _ a e)
  convert h (B.about u⁻¹) (by simpa [← Divisor.peak_pos] using z) ((subset_tsupport _).trans ((Divisor.tsupport_subset l).trans s))
    (fun x => (Divisor.le_def.1 l x).trans (b x)) u
  ext; simp

theorem boxes (h : Cellwise p) (k : Cellwise q) : ∀ᶠ α in thin G, ∀ A B, InGraphs α A B → A = 0 ∨ B = 0 ∨ p A ∧ q B := by
  filter_upwards [tendsto_star_thin.eventually h.right, k.right] with α a b A B i
  have := a B A (inGraphs_star.2 i); have := b A B i; tauto

end Cellwise

theorem cell_induction {p : Profile G → Prop} {V : Set G} (m : small ∈ thin G) (v : V ∈ 𝓝 1) (zero : p 0) (sup : ∀ ψ φ, p ψ → p φ → p (ψ ⊔ φ))
    (cell : ∀ (ψ : Profile G) (g : G), tsupport ψ ⊆ V → (∀ᶠ t : ℝ in atTop, ∃ α ∈ small, t • α = ψ) → p (ψ.about g)) (ψ) : p ψ := by
  obtain ⟨U, u, δ, d, h⟩ := eventually_thin.1 m
  obtain ⟨n, φ, g, s, rfl⟩ := ψ.exists_sup_about (inter_mem u v)
  refine Finset.sup_induction zero (fun a h b => sup a b h) fun i _ => ?_
  have s := Set.subset_inter_iff.1 (s i).1
  by_cases z : φ i = 0
  · simpa [z]
  refine cell _ _ s.2 ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ((φ i).peak / δ)] with t p b
  refine ⟨t⁻¹ • φ i, h _ (by simpa [← Divisor.peak_pos, p] using z) ((subset_tsupport _).trans ((Divisor.tsupport_smul_subset ..).trans s.1))
    (Divisor.peak_le.1 ?_), by simp [Divisor.scale_scale p.le, p.ne']⟩
  simpa [p.le, inv_mul_le_iff₀ p] using (div_le_iff₀ d).1 b

omit [IsRich Ω] in
theorem _root_.SteinbergRankThree.Generation.Stable.core {p : (P → Ω.Sub Unit) → Prop} (s : Generation.Stable k p) {f} (h : p f) (g q n) :
    p fun x => Generation.core g q n (f x) := by
  have : p ((Finset.range ⌈n / q ^ n⌉₊).sup fun a => (Finset.range n).inf fun b x => perm (g (a, b)) (f x)) :=
    Finset.sup_induction (s.const k.toClass.bot) (fun _ a _ => s.sup a) fun _ _ =>
      Finset.inf_induction (s.const k.top) (fun _ a _ => s.inf a) fun _ _ => s.copy _ h
  convert this using 2
  simp only [Generation.core, Finset.sup_apply, Finset.inf_apply]

omit [IsRich Ω] in
theorem exists_span (k : SubField Ω) (X : Ω.Sub Unit) : ∃ Y, k Y ∧ X ≤ Y ∧ ∀ ε > 0, ∃ δ > 0, ∀ C, k C → exc X C ≤ δ → exc Y C < ε := by
  refine ⟨⨅ C : {C // k C ∧ X ≤ C}, C.1, k.iInf_mem (·.2.1), le_iInf (·.2.2), fun ε e => ?_⟩
  by_contra! h
  choose C c a b using fun n : ℕ => h ((1 / 2) ^ n) (by positivity)
  let D (m : ℕ) := ⨅ n, C (n + m)
  have t : Tendsto D atTop _ := tendsto_iSup_of_monotone (monotone_nat_of_le_succ fun m => le_iInf fun n => iInf_le_of_le (n + 1) (by rw [add_assoc, add_comm 1]))
  replace t (Z) := ((continuous_excess₃ (continuous_const (y := Z)) continuous_id).tendsto _).comp t
  have x (m) : exc X (D m) ≤ 2 * (1 / 2) ^ m := excess_iInf_le_sum (fun n => (a _).trans_eq (pow_add ..)) (hasSum_geometric_two.mul_right _)
  have l : X ≤ ⨆ m, D m := excess_eq_zero₂.1 (tendsto_nhds_unique (t X) (squeeze_zero (fun _ => exc_nonneg ..) x
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 2)))
  have z := excess_eq_zero₂.2 (iInf_le (fun C : {C // k C ∧ X ≤ C} => C.1) ⟨_, k.iSup_mem fun _ => k.iInf_mem fun _ => c _, l⟩)
  obtain ⟨m, h⟩ := ((t _).eventually (gt_mem_nhds (z.trans_lt e))).exists
  exact h.not_ge ((b (0 + m)).trans (excess_mono₃ le_rfl (iInf_le _ 0)))

variable [l.NeBot]

theorem le_D_of_dense (le : l ≤ S.generic) (f : S.Fits T ψ) (f' : S.Fits T' ψ) (d : Disjoint T.sites T'.sites) {X}
    (h : ∀ A B, InGraphs ψ A B → ∀ ε > 0, ∀ᶠ x in l, exc X (T.box T' x A B) ≤ ε) : X ≤ T.D T' ψ := by
  obtain ⟨_, _, _, _, _, _, S', e, v, c, a, -⟩ := S.exists_var
  have m := a.ge (e.mem f.mem); have m' := a.ge (e.mem f'.mem); have x := c.ge (e.emb.range_self X)
  rw [← e.emb.le_iff, ← e.D_eq f.mem f'.mem d, v.le_D_iff m m' ((e.disjoint f.mem f'.mem).2 d) (e.fits f) (e.fits f') x]
  refine fun A B i => excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε p => le_of_tendsto ?_ (h A B i ε p)))
  have b : v.Values ((e.frame T).box (e.frame T') v.pt A B) ((e.frame T).box (e.frame T') · A B) :=
    ((v.values_K m A).inf (v.values_const (v.const_space m'))).sup ((v.values_const (v.const_space m)).inf (v.values_K m' B))
  exact ((v.tendsto_excess₂ (v.values_const x) b).comp (e.tendsto_generic.mono_left le)).congr (by simp [e.box_eq f.mem f'.mem])

theorem D_mem_of_nearlyIn (le : l ≤ S.generic) (f : S.Fits T ψ) (f' : S.Fits T' ψ) (d : Disjoint T.sites T'.sites)
    (h : ∀ A B, InGraphs ψ A B → NearlyIn k l (T.box T' · A B)) : k (T.D T' ψ) := by
  obtain ⟨Y, y, a, b⟩ := exists_span k (T.D T' ψ)
  refine a.antisymm (le_D_of_dense le f f' d fun A B i ε e => ?_) ▸ y
  obtain ⟨δ, p, b⟩ := b _ (half_pos e)
  filter_upwards [h A B i _ (lt_min p (half_pos e))] with x ⟨C, c, n⟩
  rw [le_min_iff] at n
  linarith [b C c ((excess_mono₃ (T.D_le_box T' x i) le_rfl).trans ((excess_le_dist₂ ..).trans n.1)), excess_triangle₄ Y C (T.box T' x A B),
    excess_le_dist₂ C (T.box T' x A B), dist_comm C (T.box T' x A B)]

theorem exists_ground {p : (P → Ω.Sub Unit) → Prop} {w : ℝ} (r : k.Rich)
    (s : Generation.Stable k p) (le : l ≤ S.generic) (n : ∀ f, p f → NearlyIn k l f) (m : small ∈ thin G)
    (h : ∀ t > (0 : ℝ), ∃ T ∈ S.frames, k T.space ∧ T.width = t * w ∧ ∀ α ∈ small, ∀ g : G, p fun x => T.K (g • x) (t • α)) :
    ∃ F : S.Ground, F.const = k ∧ (∀ T ∈ F.frames, ∀ ψ, p (T.K · ψ)) ∧
      ∀ T ∈ S.frames, k T.space → (∀ᶠ α in thin G, ∀ g : G, p fun x => T.K (g • x) α) → T ∈ F.frames := by
  have w₀ : 0 < w := let ⟨T, _, _, e, _⟩ := h 1 one_pos; by linarith [T.width_pos]
  let 𝒯 := {T ∈ S.frames | k T.space ∧ Cellwise fun ψ => p (T.K · ψ)}
  have move {T} (a : T ∈ 𝒯) (g) : T.move g ∈ 𝒯 := ⟨S.move_mem a.1 g, k.perm_mem g a.2.1, a.2.2.imp fun _ => s.copy g⟩
  replace h (t) (q : (0 : ℝ) < t) : ∃ T ∈ 𝒯, T.width = t * w ∧ ∀ α ∈ small, ∀ g : G, p fun x => T.K (g • x) (t • α) :=
    let ⟨T, a, b, c, d⟩ := h t q
    ⟨T, ⟨a, b, ((Level.thin_bot ▸ Level.tendsto_smul (⊥ : Level G) (inv_pos.2 q)).eventually m).mono fun α i g => by
      simpa [Divisor.scale_scale q.le, q.ne', T.K_smul] using d _ i g⟩, c, d⟩
  have D {T W ψ} (a : T ∈ 𝒯) (b : W ∈ 𝒯) (d : Disjoint T.sites W.sites) (f : S.Fits T ψ) (f' : S.Fits W ψ)
      (i : ∀ A B, InGraphs ψ A B → A = 0 ∨ B = 0 ∨ p (T.K · A) ∧ p (W.K · B)) : k (T.D W ψ) := by
    refine D_mem_of_nearlyIn le f f' d fun A B j => n _ ?_
    obtain rfl | rfl | i := i A B j
    iterate 2 simpa using s.const (k.inf a.2.1 b.2.1)
    exact s.sup (s.inf i.1 (s.const b.2.1)) (s.inf (s.const a.2.1) i.2)
  have K (T) (a : T ∈ 𝒯) : ∀ ψ, p (T.K · ψ) := by
    refine cell_induction m S.nhd_mem (by simpa only [T.K_zero] using s.const a.2.1) (fun _ _ a b => by simpa only [T.K_sup] using s.inf a b)
      fun ψ u v e => s.limit fun ε ε₀ => ?_
    obtain ⟨t, ⟨β, i, e⟩, q, wide⟩ := (e.and ((eventually_gt_atTop 0).and (eventually_ge_atTop (S.bound * ψ.peak / w)))).exists
    obtain ⟨W, b, width, x⟩ := h t q
    obtain ⟨j, d, -⟩ := Frame.exists_moves T.countable fun _ : Unit => W
    have f : S.Fits (W.move (j ())) ψ := .move ⟨b.1, v, width ▸ (div_le_iff₀ w₀).1 wide⟩ _
    replace b := move b (j ())
    obtain ⟨g, c, -⟩ := exists_copies (ℕ × ℕ) T.countable (W.move (j ())).countable Set.countable_empty (d ()).symm
    obtain ⟨α, near, o, o', y⟩ := ((Generation.dist_core a.1 f c ε₀).and ((S.thin_fits a.1).and ((S.thin_fits b.1).and (a.2.2.boxes b.2.2)))).exists
    obtain ⟨n, near⟩ := near.exists
    simp only [← T.K_smul]
    refine ⟨_, ?_, fun x => near (u • x)⟩
    subst e
    exact s.core (s.sup (s.const (D a b (d ()).symm o o' y)) (s.inf (s.const a.2.1) (s.copy (j ()) (x β i u)))) g _ n
  exact ⟨⟨k, 𝒯, r, fun _ a => a.1, fun q => let ⟨T, a, e, _⟩ := h _ (div_pos q w₀); ⟨T, a, by rw [e, div_mul_cancel₀ _ w₀.ne']⟩,
    fun a g => ⟨S.translate_mem a.1 g, a.2.1, a.2.2.translate g⟩, move, fun a => a.2.1,
    fun a b d f f' => D a b d f f' fun A B _ => .inr (.inr ⟨K _ a A, K _ b B⟩)⟩, rfl, K, fun T a b c => ⟨a, b, by simpa only [T.K_smul, Cellwise] using c⟩⟩

end SteinbergRankThree.Surface
