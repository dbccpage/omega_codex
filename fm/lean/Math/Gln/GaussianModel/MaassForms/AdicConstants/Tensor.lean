import Gln.GaussianModel.MaassForms.AdicConstants.Kernel

noncomputable section
namespace Maass.Adic
open Filter Topology Matrix GaussianFoundations Set Module
open Fintype (card)
open scoped Kronecker

variable {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] {ι κ : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
  {α β γ : σ → Type*} {P Q : Cond E ι} {k : Lin} [Tensor k] [Complete k] (𝒜 : Adic σ E k) (R : Chart ι) (R' : Chart κ)

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (e : m ↪ n)

variable (E) in
def incl : Matrix n m E := submatrix 1 id e

@[simp] theorem incl_transpose_mulVec (x) : (incl E e)ᵀ *ᵥ x = fun u => x (e u) := by ext; simp [incl, mulVec, dotProduct, one_apply]

@[simp] theorem incl_mulVec (x) : incl E e *ᵥ x = Function.extend e x 0 := by
  classical
  ext u; obtain ⟨u, rfl⟩ | h := em (∃ v, e v = u)
  · simp [incl, mulVec, dotProduct, one_apply, e.injective.extend_apply]
  · simp [incl, mulVec, dotProduct, one_apply, h, fun v => Ne.symm (not_exists.1 h v)]

theorem incl_conj (a : Matrix m m E) (u v) : (incl E e * a * (incl E e)ᵀ) u v = Function.extend e (fun v => Function.extend e (a · v) 0 u) 0 v := by
  simp only [← incl_mulVec, mul_apply, mulVec, dotProduct, transpose_apply, mul_comm]

theorem norm_extend_le {x : m → E} {r : ℝ} (p : 0 ≤ r) (h : ∀ u, ‖x u‖ ≤ r) (u) : ‖Function.extend e x 0 u‖ ≤ r := by
  rw [Function.extend_def]; split; exacts [h _, by simpa]

end

section
variable (e : ∀ i, κ i ↪ ι i)

def _root_.Maass.Chart.Inside (R' : Chart κ) (R : Chart ι) (e : ∀ i, κ i ↪ ι i) : Prop := ∀ i u v x y, R'.Links u v x y ↔ R.Links (e i u) (e i v) x y

theorem _root_.Maass.Chart.comap_inside : (R.comap e).Inside R e := fun _ _ _ _ _ => .rfl

theorem bounded_incl [∀ i, DecidableEq (ι i)] : Bounded fun i => incl E (e i) := Bounded.one.submatrix ..

theorem Bounded.conj [∀ i, DecidableEq (ι i)] {a : ∀ i, Matrix (κ i) (κ i) E} (h : Bounded a) : Bounded fun i => incl E (e i) * a i * (incl E (e i))ᵀ :=
  ((bounded_incl e).mul h).mul (bounded_incl e).transpose

@[simp] theorem null_extend {x : ∀ i, κ i → E} : (Null fun i => Function.extend (e i) (x i) 0) ↔ Null x := by
  classical
  exact ⟨fun h => by simpa only [(e _).injective.extend_apply] using h.comp (e ·), fun h C => (h C).mono fun _ => norm_extend_le _ (Real.exp_nonneg _)⟩

variable {R R' e} in
theorem op_inside [∀ i, DecidableEq (ι i)] (h : R'.Inside R e) {a} (b : Bounded a) : 𝒜.op R' a = 𝒜.op R fun i => incl E (e i) * a i * (incl E (e i))ᵀ := by
  rw [op_eq _ _ b, op_eq _ _ (b.conj e)]
  refine congrArg _ (Chart.kernel_eq (e ·) h (by simp [incl_conj, (e _).injective.extend_apply]) fun i u v n => ?_)
  constructor <;> refine by_contra fun h : ¬∃ _, _ => n ?_ <;> simp [incl_conj, Function.extend_def, h]

variable {R R' e} in
theorem ker_inside_le (h : R'.Inside R e) (P) : 𝒜.ker R' P ≤ 𝒜.ker R fun x => P fun i u => x i (e i u) := (ker_le_iff ..).2 fun Y w => by
  classical
  obtain ⟨p, proj⟩ := exists_isProj Y
  have k i : IsProj ((Y i).map (incl E (e i)).mulVecLin) (incl E (e i) * p i * (incl E (e i))ᵀ) :=
    ⟨fun u v => incl_conj _ (p i) u v ▸ norm_extend_le _ zero_le_one (fun _ => norm_extend_le _ zero_le_one ((proj i).norm_le · _) _) _,
      fun x => ⟨_, (proj i).mem ((incl E (e i))ᵀ *ᵥ x), by simp only [← mulVec_mulVec]; rfl⟩,
      by simp +contextual [← mulVec_mulVec, (e _).injective.extend_apply, (proj i).fix]⟩
  rw [sub_eq _ _ proj, op_inside 𝒜 h (bounded_proj proj), ← sub_eq _ _ k]
  exact sub_le_ker _ _ fun x m k => w _ (m.comp (e ·)) fun i => by obtain ⟨y, m, k⟩ := k i; simpa [← k, (e _).injective.extend_apply]

theorem top_comap : 𝒜.top (R.comap e) = 𝒜.ker R fun x => Null fun i (u : ↥(range (e i))ᶜ) => x i u := by
  classical
  have b := (Bounded.one (E := E)).conj e
  rw [ker_congr (Q := Kills fun i => 1 - incl E (e i) * (1 : Matrix (κ i) (κ i) E) * (incl E (e i))ᵀ), ker_kills _ _ (.sub .one b), op_sub _ _ .one b]
  · refine le_antisymm (fun x m => ?_) fun x ⟨t, z⟩ => ?_
    · have f := op_inside 𝒜 (R.comap_inside e) .one ▸ op_one _ _ m
      have t := f ▸ op_mem_top 𝒜 R _ x
      exact ⟨t, Lin.Map.mem_preimage.2 (Lin.Sub.mem_bot.2 (sub_eq_zero.2 ((op_one _ _ t).trans f.symm)))⟩
    rw [← op_inside 𝒜 (R.comap_inside e) .one] at z
    rw [← op_one _ _ t, sub_eq_zero.1 (Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 z))]; exact op_mem_top ..
  intro x _
  simp only [Kills, sub_mulVec, ← mulVec_mulVec, one_mulVec, incl_mulVec, incl_transpose_mulVec]
  refine forall_congr' fun C => eventually_congr (.of_forall fun i => Subtype.forall.trans (forall_congr' fun u => ?_))
  obtain ⟨u, rfl⟩ | h := em (∃ v, e i v = u); simp [(e _).injective.extend_apply, Real.exp_nonneg]; simp [h]

theorem tendsto_top_comap : Tendsto (fun i => rk (𝒜.top R) * (card (κ i) / card (ι i))) σ.𝒰 (𝓝 (rk (𝒜.top (R.comap e)))) := by
  classical
  have (i : σ) : coords E (Finset.univ.map (e i)) = incl E (e i) * (1 : Matrix (κ i) (κ i) E) * (incl E (e i))ᵀ := ext_iff_mulVec.2 fun x => funext fun u => by
    obtain ⟨u, rfl⟩ | h := em (∃ v, e i v = u) <;> simp [← mulVec_mulVec, coords, mulVec_diagonal, (e _).injective.extend_apply, *]
  rw [top_eq 𝒜 (R.comap e), op_inside 𝒜 (R.comap_inside e) .one]
  simpa only [this, Finset.card_map, Finset.card_univ] using tendsto_coords 𝒜 R fun i => Finset.univ.map (e i)

theorem ker_comap {P : Cond E κ} (h : IsCond P) : 𝒜.ker (R.comap e) P = 𝒜.top (R.comap e) ⊓ 𝒜.ker R fun x => P fun i u => x i (e i u) := by
  classical
  obtain ⟨a, b, h⟩ := h
  rw [ker_congr _ _ h, ker_kills _ _ b, ker_congr (Q := Kills fun i => incl E (e i) * a i * (incl E (e i))ᵀ), ker_kills _ _ (b.conj e),
    op_inside 𝒜 (R.comap_inside e) b, ← inf_assoc, inf_eq_left.2 ((top_comap ..).trans_le (ker_le_top ..))]
  exact fun x m => by simp [h _ (m.comp (e ·)), Kills, ← mulVec_mulVec]

theorem top_comap_inf (h : IsCond P) : 𝒜.top (R.comap e) ⊓ 𝒜.ker R P = 𝒜.ker (R.comap e) fun x => P fun i => Function.extend (e i) (x i) 0 := by
  classical
  have k := preimage_ker 𝒜 R (Bounded.one.conj e) h
  simp only [← op_inside 𝒜 (R.comap_inside e) .one, ← mulVec_mulVec, one_mulVec, incl_mulVec, incl_transpose_mulVec] at k
  rw [ker_comap _ _ _ (by simpa using h.comp (bounded_incl e)), ← k]
  ext x; exact and_congr_right fun m => by simp [op_one _ _ m, ker_le_top _ _ _ ((top_comap 𝒜 R e).le m)]

end

theorem exists_chart (h : σ.Poly fun i => card (ι i)) (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) {S : Set Site} (c : S.Countable) :
    ∃ R : Chart ι, Disjoint S R.sites ∧ 𝒜.top R = ⊤ := by
  classical
  obtain ⟨⟨j, h⟩, j', base⟩ := And.intro (Scale.Poly.N.mul h) σ.le_base
  obtain ⟨u, inj, new⟩ := Site.exists_new (Fin (j' * j)) c
  let T := Finset.univ.map ⟨u, inj⟩
  let d i := card (T → Fin (σ.base i))
  have e i : ι i × Fin (d i / card (ι i)) ↪ (T → Fin (σ.base i)) :=
    (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_div_le ..)).some
  have full : 𝒜.top (.full σ T) = ⊤ := by rw [top_eq, op_eq _ _ .one, Chart.kernel_full_one, 𝒜.act_unit]; simp
  refine ⟨((Chart.full σ T).comap e).fst, by simpa [disjoint_right, T], eq_of_le_of_rk_le le_top ?_⟩
  rw [top_eq, op_eq _ _ .one, Chart.kernel_fst_one, ← op_eq _ _ .one, ← top_eq, show rk (⊤ : k.Sub Unit) = 1 - 0 by simp]
  refine le_of_tendsto_of_tendsto (σ.tendsto_cast.inv_tendsto_atTop.const_sub 1) (tendsto_top_comap 𝒜 _ e) ?_
  filter_upwards [h, base, n] with i h base n
  have big : (σ.N i * card (ι i) : ℝ) ≤ d i := mod_cast h.trans (by simpa [d, T, pow_mul, -Finset.mem_map] using Nat.pow_le_pow_left base j)
  have div : (d i : ℝ) < card (ι i) * ((d i / card (ι i) : ℕ) + 1) := mod_cast Nat.lt_mul_div_succ _ Fintype.card_pos
  have p := σ.N_pos i
  rw [full, rk_top, Nat.card_unique, Nat.cast_one, one_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, le_div_iff₀ (big.trans_lt' (by positivity))]
  rw [← le_inv_mul_iff₀ (by positivity)] at big
  change (1 - (σ.N i : ℝ)⁻¹) * _ ≤ _; linarith

section
variable (d : Disjoint R.sites R'.sites) {a : ∀ i, Matrix (α i) (ι i) E} {b : ∀ i, Matrix (β i) (κ i) E} {x : ∀ i, ι i × κ i → E}

theorem kronecker_mulVec_apply {m n m' n' : Type*} [Fintype n] [Fintype n'] (a : Matrix m n E) (b : Matrix m' n' E) (x u) :
    (a ⊗ₖ b *ᵥ x) u = (a *ᵥ fun v => b u.2 ⬝ᵥ fun w => x (v, w)) u.1 := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem Kills.swap (h : Kills (fun i => a i ⊗ₖ b i) x) : Kills (fun i => b i ⊗ₖ a i) fun i u => x i u.swap :=
  (Null.comp h fun _ => Prod.swap).congr (.of_forall fun i => funext fun u => Fintype.sum_equiv (.prodComm ..) _ _ (by simp [mul_comm]))

theorem Kills.left {c : ∀ i, Matrix (γ i) (ι i) E} (h : Kills (fun i => a i ⊗ₖ b i) x) (m : Moderate x) (hb : Bounded b)
    (l : ∀ x, Moderate x → Kills a x → Kills c x) : Kills (fun i => c i ⊗ₖ b i) x := fun C => by
  refine (uniformly (S := fun i (y : ι i → E) => y = 0 ∨ ∃ u, y = fun v => b i u ⬝ᵥ fun w => x i (v, w))
    (p := fun i y => ∀ u, ‖(c i *ᵥ y) u‖ ≤ Real.exp (C * σ.N i)) (by simp) fun y s => l y ?_ (Null.mono h 0 (.of_forall fun i r p l v => ?_)) C).mono
      fun i h u => (congrArg _ (kronecker_mulVec_apply (c i) (b i) (x i) u)).trans_le (h _ (.inr ⟨_, rfl⟩) _)
  · obtain ⟨D, hb⟩ := hb
    refine m.mono D (hb.mono fun i h r p l v => ?_)
    obtain e | ⟨u, e⟩ := s i <;> rw [e]; exacts [by simp; positivity, norm_dotProduct_le (Real.exp_nonneg _) p.le (h u) fun _ => l _]
  obtain e | ⟨u, e⟩ := s i; exacts [by simp [e, p.le], by simpa [e, kronecker_mulVec_apply] using l (v, u)]

theorem op_kronecker {a : ∀ i, Matrix (ι i) (ι i) E} {b : ∀ i, Matrix (κ i) (κ i) E} (h : Bounded a) (h' : Bounded b) :
    (𝒜.op (R.tens R' d) fun i => a i ⊗ₖ b i) = 𝒜.op R a * 𝒜.op R' b := by
  rw [op_eq _ _ h, op_eq _ _ h', op_eq _ _ (h.kronecker h'), 𝒜.act_tens R R' d h h']

theorem op_comm (d : Disjoint R.sites R'.sites) (a b) : 𝒜.op R a * 𝒜.op R' b = 𝒜.op R' b * 𝒜.op R a := Lin.Map.ext fun x => by
  have i := On.indep (on_op 𝒜 R a) (on_op 𝒜 R' b) (by simpa)
  obtain ⟨z, m, e⟩ := (map_tens i .fst).le (x := fun p => Sum.elim x (𝒜.op R' b x) p.2) (by simp [Lin.Map.mem_graph])
  simp only [SetLike.mem_coe, Lin.Sub.mem_group, Lin.Sub.mem_tens, Lin.Map.mem_graph] at m
  replace e u v : z (.inl u, v) = Sum.elim x (𝒜.op R' b x) v := by simpa using congrFun e (u, v)
  simp only [e] at m
  exact (m.1 (.inr ())).trans ((congrArg _ (m.1 (.inl ()))).trans (m.2 (.inr ()))).symm

theorem top_tens : 𝒜.top (R.tens R' d) = 𝒜.top R ⊓ 𝒜.top R' := by
  classical
  have := op_kronecker 𝒜 R R' d .one .one
  simp only [one_kronecker_one] at this
  rw [top_eq, this]; exact (Lin.Map.image_comp ..).trans (image_of_indep (On.indep (on_op ..) (on_top ..) (by simpa)))

theorem ker_kronecker (h : Bounded a) (h' : Bounded b) :
    𝒜.ker (R.tens R' d) (Kills fun i => a i ⊗ₖ b i) = 𝒜.ker R (Kills a) ⊓ 𝒜.top R' ⊔ 𝒜.top R ⊓ 𝒜.ker R' (Kills b) := by
  obtain ⟨⟨p, hp, e⟩, q, hq, e'⟩ := And.intro (isCond_kills h) (isCond_kills h')
  rw [ker_congr _ _ e, ker_congr _ _ e', ker_congr (P := Kills fun i => a i ⊗ₖ b i) (Q := Kills fun i => p i ⊗ₖ q i) _ _ fun x m =>
    ⟨fun k => ((k.left m h' (e · · |>.1)).swap.left (m.comp _) hp (e' · · |>.1)).swap, fun k => ((k.left m hq (e · · |>.2)).swap.left (m.comp _) h (e' · · |>.2)).swap⟩]
  have i {X Y : k.Sub Unit} (x : On R.sites X) (y : On R'.sites Y) := (On.indep x y (by simpa)).rk_inf
  refine (eq_of_le_of_rk_le ?_ ?_).symm <;> rw [ker_kills _ _ (hp.kronecker hq), op_kronecker _ _ _ _ hp hq]
  · rw [top_tens]
    refine sup_le (fun x m => ⟨⟨ker_le_top _ _ _ m.1, m.2⟩, ?_⟩) fun x => by simp +contextual [ker_kills _ _ hq]
    simpa using ((ker_kills 𝒜 R hp).le (op_mem 𝒜 R' q (On.compl (on_ker ..) (by simpa using d.symm)) m.1)).2
  have r := (𝒜.op (R.tens R' d) fun i => p i ⊗ₖ q i).rk_exact (𝒜.top (R.tens R' d))
  have s := (𝒜.op R p).rk_exact (𝒜.top R)
  have t := (𝒜.op R' q).rk_exact (𝒜.top R')
  have u := rk_sup_add_inf (𝒜.ker R (Kills p) ⊓ 𝒜.top R') (𝒜.top R ⊓ 𝒜.ker R' (Kills q))
  rw [image_top, ← ker_kills _ _ ‹_›] at s t
  rw [image_top, op_kronecker _ _ _ _ hp hq, Lin.Map.range, Lin.Map.mul_eq_comp, Lin.Map.image_comp,
    image_of_indep (On.indep (on_op ..) ((on_op ..).image (Class.top _)) (by simpa)), i ((on_op ..).image (Class.top _)) ((on_op ..).image (Class.top _))] at r
  conv_rhs at r => rw [top_tens, i (on_top ..) (on_top ..)]
  rw [inf_inf_inf_comm, inf_eq_left.2 (ker_le_top ..), inf_eq_right.2 (ker_le_top ..), i (on_ker ..) (on_ker ..), i (on_ker ..) (on_top ..), i (on_top ..) (on_ker ..)] at u
  rw [← s, ← t] at r u; rw [Lin.Map.mul_eq_comp]; linarith

theorem ker_left [∀ i, DecidableEq (κ i)] (h : Bounded a) :
    𝒜.ker (R.tens R' d) (Kills fun i => a i ⊗ₖ (1 : Matrix (κ i) (κ i) E)) = 𝒜.ker R (Kills a) ⊓ 𝒜.top R' := by
  rw [ker_kronecker _ _ _ _ h .one, ker_eq_bot 𝒜 R' (by simp [Kills])]; simp

theorem ker_right [∀ i, DecidableEq (ι i)] (h : Bounded b) :
    𝒜.ker (R.tens R' d) (Kills fun i => (1 : Matrix (ι i) (ι i) E) ⊗ₖ b i) = 𝒜.top R ⊓ 𝒜.ker R' (Kills b) := by
  rw [ker_kronecker _ _ _ _ .one h, ker_eq_bot 𝒜 R (by simp [Kills])]; simp

theorem ker_tens_comm (P) : 𝒜.ker (R'.tens R d.symm) P = 𝒜.ker (R.tens R' d) fun x => P fun i u => x i u.swap := by
  have {ι κ : σ → Type} (R : Chart ι) (R' : Chart κ) (d) : (R'.tens R d).Inside (R.tens R' d.symm) fun _ => (Equiv.prodComm ..).toEmbedding :=
    fun _ _ _ _ _ => by rw [Chart.links_tens, Chart.links_tens, union_comm]; exact and_congr_right' and_comm
  exact (ker_inside_le 𝒜 (this R R' d.symm) P).antisymm (ker_inside_le 𝒜 (this R' R d) fun x => P fun i u => x i u.swap)

end

end Maass.Adic
