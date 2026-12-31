import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.JoinExistence
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.Defs
import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Descent

noncomputable section
namespace FormsAsCovers.Rate.Match
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Laurent.Converse Lin.Sub Filter Topology Grand.Variety
open QuaternionForms (Rk Mx.rk)
open scoped Pointwise

variable {K ι κ I : Type} [OpField K] [Fintype ι] {S T : Set Site}

abbrev sp (v : κ → ι → K) := times (.range v) (line 1)

theorem familySpan_le {v : κ → ι → K} {X} : sp v ≤ X ↔ ∀ a, v a ∈ X := times_line_le.trans (by simp)

theorem mem_familySpan_self (v : κ → ι → K) (a) : v a ∈ sp v := familySpan_le.1 le_rfl a

theorem mod_familySpan [Finite κ] (v : κ → ι → K) : mod (sp v) = .span _ (.range v) :=
  le_antisymm ((familySpan_le (X := ⟨_, _, Submodule.fg_span (Set.finite_range v), rfl⟩)).2 fun a => Submodule.subset_span ⟨a, rfl⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 (mem_familySpan_self v)))

theorem mem_familySpan [Fintype κ] {v : κ → ι → K} {x : ι → K} : x ∈ sp v ↔ ∃ c : κ → K, ∀ i, ∑ a, v a i * c a = x i := by
  rw [← mem_mod, mod_familySpan, Submodule.mem_span_range_iff_exists_fun, MulOpposite.op_surjective.comp_left.exists]; simp [funext_iff]

theorem rank_familySpan [Fintype κ] (v : κ → ι → K) : rk (sp v) = Mx.rk (.of fun i a => v a i) := by
  rw [← Grand.Transport.toReal_Rk_mod, mod_familySpan, ← ENNReal.toReal_ofReal (QuaternionForms.Mx.rk_nonneg _), ← QuaternionForms.Mx.Rk_img]
  congr 2; ext x
  rw [← mod_familySpan, mem_mod, mem_familySpan]; simp [QuaternionForms.Mx.img, funext_iff, Matrix.mulVec, dotProduct]

theorem times_familySpan {μ : Type} (u : μ → ι → K) (v : κ → ι → K) : times (.range u) (sp v) = sp fun a : μ × κ => u a.1 * v a.2 :=
  le_antisymm (times_times.trans (times_mono (by rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩; exact ⟨(a, b), rfl⟩) le_rfl))
    (familySpan_le.2 fun _ => mem_times ⟨_, rfl⟩ (mem_familySpan_self ..))

theorem map_familySpan {μ : Type} [Fintype μ] (f : μ → ι) (v : κ → ι → K) : (sp v).map (.pull f) = sp (v · ∘ f) := by
  rw [map_times, map_line, ← Set.range_comp]; rfl

theorem exc_image_dg_eq_rk_sub (u : ι → K) (X) : exc ((dg u).image X) X = rk (times (.range (cond · u 1)) X) - rk X := by
  rw [show times (.range (cond · u 1)) X = (dg u).image X ⊔ X from eq_of_forall_ge_iff fun Y => by
    rw [times_le, Set.forall_mem_range, sup_le_iff, Lin.Map.image_le_iff]; simp [SetLike.le_def, and_comm]]
  rfl

theorem exists_familySpan_eq {X : (lin K).Sub ι} (c : T.Countable) (o : On Tᶜ X) : ∃ (n : ℕ) (v : Fin n → ι → K), Lies Tᶜ v ∧ sp v = X := by
  obtain ⟨n, v, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (fg_mod X)
  replace e : sp v = X := SetLike.ext fun x => by rw [← mem_mod, mod_familySpan, e]; rfl
  obtain ⟨g, fix, l⟩ := Lies.exists_copy (x := X) o c (Nominal.lies v)
  refine ⟨n, g • v, l, Eq.trans (eq_of_forall_ge_iff ((MulAction.surjective g).forall.2 fun Y => ?_)) fix⟩
  simp only [← perm_eq, Emb.le_iff, ← e, familySpan_le]
  simp only [← line_le, Pi.smul_apply, ← smul_line, ← perm_eq, Emb.le_iff]

theorem exists_root {q : Polynomial ℤ} {t : ℕ} (d : .X - (t : Polynomial ℤ) ∣ q) (c : S.Countable) {x : K} (o : Lies Sᶜ x) :
    ∃ y : K, Lies Sᶜ y ∧ q.aeval y = 0 ∧ ‖y - x‖ ≤ ‖q.aeval x‖ := by
  obtain ⟨z, l, e⟩ : ∃ z, Lies Sᶜ z ∧ q.aeval x * z * q.aeval x = q.aeval x := by
    obtain ⟨z, e⟩ := OpField.regular (q.aeval x)
    obtain ⟨g, fix, l⟩ := o.exists_copy c (Nominal.lies z)
    exact ⟨_, l, by simpa [← Polynomial.aeval_smul, fix] using congrArg (g • ·) e⟩
  refine ⟨x - (x - t) * (z * q.aeval x), (lying K _).sub_mem o ((lying K _).mul_mem ((lying K _).sub_mem o (natCast_mem ..))
    ((lying K _).mul_mem l (Lies.of o fun g e => by rw [← Polynomial.aeval_smul, e]))), ?_, by
      simpa using (rank_mul_le_right (x - t) _).trans (rank_mul_le_right z (q.aeval x))⟩
  have ker (f : Polynomial ℤ) {m} (h : q.aeval x * m = 0) : q.aeval x * (f.aeval x * m) = 0 := by rw [((Commute.all q f).map _).left_comm, h, mul_zero]
  have same (f : Polynomial ℤ) {m} (h : q.aeval x * m = 0) : f.aeval (x - (x - t) * (z * q.aeval x)) * m = f.aeval x * m := by
    induction f using Polynomial.induction_on with
    | C => simp
    | add f g p q => simp only [map_add, add_mul, p, q]
    | monomial n a ih =>
      rw [pow_succ', mul_left_comm (Polynomial.C a)]
      generalize Polynomial.C a * Polynomial.X ^ n = f at ih
      rw [map_mul, mul_assoc _ _ m, ih, map_mul, Polynomial.aeval_X, Polynomial.aeval_X, sub_mul x]
      simp only [mul_assoc, ker _ h, mul_zero, sub_zero]
  have zero : q.aeval x * (1 - z * q.aeval x) = 0 := by simp [mul_sub, ← mul_assoc, e]
  obtain ⟨f, eq⟩ := exists_eq_mul_left_of_dvd d
  have k (y : K) : q.aeval y = f.aeval y * (y - t) := by simp [eq]
  have e : x - (x - t) * (z * q.aeval x) - t = (.X - t : Polynomial ℤ).aeval x * (1 - z * q.aeval x) := by
    simp only [map_sub, Polynomial.aeval_X, map_natCast]; noncomm_ring
  rw [k (x - _), e, same f (ker _ zero), ← mul_assoc, ← map_mul, ← eq, zero]

variable (K) in
structure Result (x y : K) (J R : ℕ) (N G : Set K) (S A : Set Site) (η ζ : ℝ) extends Sheaf.Means K R where
  X : (lin K).Sub Bool
  lies (b) : Lies Sᶜ (Λ b)
  off : On Aᶜ X
  joins : Joins x y J N G Λ X η ζ

variable (W : Ultrafilter I)

variable (K) in
def close : Subring ((I → K) × Power K W) where
  carrier := {x | ∃ y, Rep y x.2 ∧ Tendsto (fun ω => x.1 ω - y ω) W (𝓝 0)}
  one_mem' := ⟨_, .one, by simp⟩
  zero_mem' := ⟨_, .zero, by simp⟩
  add_mem' := fun ⟨_, r, s⟩ ⟨_, t, u⟩ => ⟨_, r.add t, by simpa [sub_add_sub_comm] using s.add u⟩
  neg_mem' := fun ⟨_, r, s⟩ => ⟨_, zero_sub (G := Power K W) _ ▸ Rep.zero.sub r, by simpa [neg_add_eq_sub] using s.neg⟩
  mul_mem' {a b} := fun ⟨x, r, s⟩ ⟨y, t, u⟩ => ⟨_, r.mul t, squeeze_zero_norm (fun ω => (congrArg norm (by simp [mul_sub, sub_mul])).trans_le <|
    norm_add_le_of_le (rank_mul_le_left (a.1 ω - x ω) (b.1 ω)) (rank_mul_le_right (x ω) (b.1 ω - y ω))) (by simpa using s.norm.add u.norm)⟩

variable {W}

theorem tendsto_rank_familySpan [Finite κ] {v : I → κ → ι → K} {w : κ → ι → Power K W} (h : ∀ a i, ((v · a i), w a i) ∈ close K W) :
    Tendsto (fun ω => rk (sp (v ω))) W (𝓝 (rk (sp w))) := by
  have := Fintype.ofFinite κ
  choose y r t using h
  simp only [rank_familySpan]
  refine (Rep.tendsto_rk fun i a => r a i).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun ω => ?_) (by
    simpa using tendsto_finsetSum .univ fun i _ => tendsto_finsetSum .univ fun a _ => (t a i).norm))
  have k (a b : Matrix ι κ K) : Mx.rk a - Mx.rk b ≤ ∑ i, ∑ j, ‖a i j - b i j‖ :=
    le_trans (by simpa using QuaternionForms.Mx.rk_add_le (a - b) b) ((QuaternionForms.Mx.rk_le_sum (a - b)).trans (by simp))
  exact abs_sub_le_iff.2 ⟨(k ..).trans (by simp [norm_sub_rev]), k ..⟩

theorem Result.descend [Unbounded (W : Filter I)] {x y : K} {J R : ℕ} {N G : Set K} {η ζ η' ζ' : ℝ} (fN : N.Finite) (fG : G.Finite) (cS : S.Countable)
    (cT : T.Countable) (r : Result _ (Power.diag W x) (Power.diag W y) J R (Power.diag W '' N) (Power.diag W '' G) S T η ζ) (p : η < η') (q : ζ < ζ') :
    Nonempty (Result K x y J R N G S T η' ζ') := by
  obtain ⟨m, X, lies, off, joins⟩ := r
  obtain ⟨n, v, o, rfl⟩ := exists_familySpan_eq cT off
  have rep {S : Set Site} {z : Power K W} (c : S.Countable) (l : Lies Sᶜ z) : ∃ u, Rep u z ∧ Lies Sᶜ u := by
    obtain ⟨u, r⟩ := exists_rep z
    obtain ⟨g, e, l⟩ := l.exists_copy c r.1
    exact ⟨_, e ▸ r.smul g, l⟩
  choose u ru ou using fun a b => rep cT ((o.apply a).apply b)
  have (b : Bool) : ∃ L : I → K, (L, m.Λ b) ∈ close K W ∧ ∀ ω, Lies Sᶜ (L ω) ∧ (∏ t ∈ m.T b, (.X - t) : Polynomial ℤ).aeval (L ω) = 0 := by
    obtain ⟨L, r, l⟩ := rep cS (lies b)
    obtain ⟨t, k⟩ := (m.T b).eq_empty_or_nonempty.resolve_left fun e => by simpa [e] using m.root b
    have dvd := Finset.dvd_prod_of_mem (fun t : ℕ => (.X - t : Polynomial ℤ)) k
    choose L' l root near using fun ω => exists_root (t := t) (x := L ω) dvd cS (l.apply ω)
    have k (f : Polynomial ℤ) : Rep (fun ω => f.aeval (L ω)) (f.aeval (m.Λ b)) := by
      induction f using Polynomial.induction_on with
      | C a => simpa using Rep.const (U := W) (a : K)
      | add f g p q => simpa only [map_add, Pi.add_def] using p.add q
      | monomial n a ih => simpa only [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, Polynomial.aeval_X, Pi.mul_def] using ih.mul r
    exact ⟨L', ⟨L, r, squeeze_zero_norm near (by simpa only [m.root, norm_zero] using (k (∏ t ∈ m.T b, (.X - t))).tendsto)⟩, fun ω => ⟨l ω, root ω⟩⟩
  choose L rL ok using this
  have const (z : K) : (fun _ => z, Power.diag W z) ∈ close K W := ⟨_, .const z, by simp⟩
  replace ru a b : (u a b, v a b) ∈ close K W := ⟨_, ru a b, by simp⟩
  have := fN.to_subtype
  have onto b : ∀ᶠ ω in W, 1 - η' ≤ rk ((sp (u · · ω)).map (.pull fun _ : Unit => b)) := by
    have := joins.onto b
    simp only [map_familySpan] at this ⊢
    exact (tendsto_rank_familySpan fun a _ => ru a b).eventually_const_le (lt_of_lt_of_le (by linarith) this)
  have graph : ∀ᶠ ω in W, rk (times ((fun (t : K × ℕ) b => t.1 * ((L b ω * x) ^ t.2 * y ^ (J - t.2))) '' N ×ˢ Set.Iic J) (sp (u · · ω))) ≤ 1 + η' := by
    have := joins.graph
    rw [← Set.image_id (Set.Iic J), ← Set.prodMap_image_prod, Set.image_image] at this
    simp only [Set.image_eq_range, times_familySpan] at this ⊢
    exact Tendsto.eventually_le_const (this.trans_lt (by linarith)) (tendsto_rank_familySpan fun a b => (close K W).mul_mem ((close K W).mul_mem (const a.1.1.1)
      ((close K W).mul_mem (pow_mem ((close K W).mul_mem (rL b) (const x)) a.1.1.2) (pow_mem (const y) (J - a.1.1.2)))) (ru a.2 b))
  have keeps g (k : g ∈ G) : ∀ᶠ ω in W, exc ((dg fun _ => g).image (sp (u · · ω))) (sp (u · · ω)) ≤ ζ' := by
    have := joins.keeps _ ⟨g, k, rfl⟩
    simp only [exc_image_dg_eq_rk_sub, times_familySpan] at this ⊢
    refine Tendsto.eventually_le_const (this.trans_lt q) (.sub (tendsto_rank_familySpan ?_) (tendsto_rank_familySpan ru))
    rintro ⟨_ | _, a⟩ b; exacts [(close K W).mul_mem (one_mem _) (ru a b), (close K W).mul_mem (const g) (ru a b)]
  obtain ⟨ω, onto, graph, keeps⟩ := ((eventually_all.2 onto).and (graph.and (fG.eventually_all.2 keeps))).exists
  exact ⟨⟨(L · ω), m.T, m.disjoint, m.subset, fun b => (ok b ω).2⟩, _, fun b => (ok b ω).1,
    on_times (Set.forall_mem_range.2 fun a b => (ou a b).apply ω) (on_line fun _ => (lying K _).one_mem), onto, graph, keeps⟩

end FormsAsCovers.Rate.Match
