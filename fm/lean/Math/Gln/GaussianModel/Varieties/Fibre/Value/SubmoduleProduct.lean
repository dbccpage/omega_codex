import Gln.GaussianModel.Varieties.Fibre.Cubic.Defect

set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Topology Module RamanujanBound Function Finset
open Jets (rlen)
open Fintype (card)

variable {I A Λ Q J : Type} [CommRing A] [Ring Λ] [AddCommGroup Q] [Module Λ Q] [Fintype J] {w : I → Type} [∀ i, Fintype (w i)] [∀ i, DecidableEq (w i)]
  {P P' P'' : I → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, AddCommGroup (P' i)] [∀ i, Module A (P' i)] [∀ i, AddCommGroup (P'' i)] [∀ i, Module A (P'' i)]

variable (A Λ Q w) in
structure Action where
  op : (∀ i, Matrix (w i) (w i) A) →+* End Λ Q
  filter : Ultrafilter I
  congr {m n} : (∀ᶠ i in filter, m i = n i) → op m = op n

variable (A Q w P) in
abbrev Fun := (∀ i, w i → Dual A (P i)) → Q

variable (Λ) in
def push (f : ∀ i, P i →ₗ[A] P' i) : Fun A Q w P →ₗ[Λ] Fun A Q w P' := .funLeft Λ Q fun l i u => l i u ∘ₗ f i

variable (w J) in
structure Coords (E : ∀ i, Submodule A (P i)) where
  vec : J → ∀ i, w i → P i
  cov : J → ∀ i, w i → Dual A (P i)
  mem (j i u) : vec j i u ∈ E i
  sum (i) : ∀ x ∈ E i, ∑ j, ∑ u, cov j i u x • vec j i u = x

variable {E F : ∀ i, Submodule A (P i)} {E' : ∀ i, Submodule A (P' i)} {s : Fun A Q w P} {β : I → Type} [∀ i, Fintype (β i)]

theorem sum_extend {α β M N K : Type} [Fintype α] [Fintype β] [Zero M] [Zero N] [AddCommMonoid K] (e : α ↪ β) (f : α → M) (g : α → N) (φ : M → N → K) (z : φ 0 0 = 0) :
    ∑ b, φ (extend e f 0 b) (extend e g 0 b) = ∑ a, φ (f a) (g a) :=
  .symm <| Fintype.sum_of_injective e e.injective _ _ (fun b n => by simpa only [extend_apply' _ _ _ n]) (by simp [e.injective.extend_apply])

theorem exists_coords (v : ∀ i, β i → P i) (l : ∀ i, β i → Dual A (P i)) (mem : ∀ i b, v i b ∈ E i) (sum : ∀ i, ∀ x ∈ E i, ∑ b, l i b x • v i b = x) {C : ℝ}
    (le : ∀ i, card (β i) ≤ C * card (w i)) : Nonempty (Coords (Fin ⌈C⌉₊) w E) := by
  have e (i) : β i ↪ Fin ⌈C⌉₊ × w i := (Embedding.nonempty_of_card_le (Nat.cast_le.1 ((le i).trans (by simp; gcongr; exact Nat.le_ceil C)))).some
  exact ⟨fun j i u => extend (e i) (v i) 0 (j, u), fun j i u => extend (e i) (l i) 0 (j, u), fun j i u => by unfold extend; split_ifs <;> simp [mem],
    fun i x m => (Fintype.sum_prod_type _).symm.trans ((sum_extend (e i) (l i) (v i) (· x • ·) (by simp)).trans (sum i x m))⟩

namespace Action
variable (θ : Action A Λ Q w)

def pure : (∀ i, w i → P i) →+ Q →ₗ[Λ] Fun A Q w P :=
  .mk' (fun v => .pi fun l => θ.op fun i => .of fun a b => l i a (v i b)) fun _ _ => by
    ext; simp only [LinearMap.pi_apply, LinearMap.add_apply, Pi.add_apply, map_add]; rw [← LinearMap.add_apply, ← map_add]; rfl

theorem pure_apply (v : ∀ i, w i → P i) (q l) : θ.pure v q l = θ.op (fun i => .of fun a b => l i a (v i b)) q := rfl

variable (E) in
def span : Submodule Λ (Fun A Q w P) := ⨆ (v) (_ : ∀ i u, v i u ∈ E i), (θ.pure v).range

theorem pure_mem {v} (h : ∀ i u, v i u ∈ E i) (q) : θ.pure v q ∈ θ.span E := Submodule.mem_iSup_of_mem v (Submodule.mem_iSup_of_mem h ⟨q, rfl⟩)

theorem span_le {N} (h : ∀ v, (∀ i u, v i u ∈ E i) → ∀ q, θ.pure v q ∈ N) : θ.span E ≤ N := iSup₂_le fun v m => Set.range_subset_iff.2 (h v m)

theorem span_mono (h : ∀ i, E i ≤ F i) : θ.span E ≤ θ.span F := θ.span_le fun _ m => θ.pure_mem fun i u => h i (m i u)

variable {θ} in
@[elab_as_elim] theorem induction {p : Fun A Q w P → Prop} (m : s ∈ θ.span E) (pure : ∀ v, (∀ i u, v i u ∈ E i) → ∀ q, p (θ.pure v q)) (add : ∀ s t, p s → p t → p (s + t)) : p s := by
  rw [span, iSup_subtype'] at m
  exact Submodule.iSup_induction (motive := p) _ m (fun v => Set.forall_mem_range.2 (pure v v.2)) (by simpa using pure 0 (by simp) 0) add

theorem push_pure (f : ∀ i, P i →ₗ[A] P' i) (v q) : push Λ f (θ.pure v q) = θ.pure (fun i u => f i (v i u)) q := rfl

theorem push_mem {f : ∀ i, P i →ₗ[A] P' i} (h : ∀ i, ∀ x ∈ E i, f i x ∈ E' i) (m : s ∈ θ.span E) : push Λ f s ∈ θ.span E' :=
  θ.span_le (N := (θ.span E').comap (push Λ f)) (fun _ m => θ.pure_mem fun i u => h i _ (m i u)) m

theorem map_span (f : ∀ i, P i →ₗ[A] P' i) : (θ.span E).map (push Λ f) = θ.span fun i => (E i).map (f i) :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ => θ.push_mem fun _ _ => Submodule.mem_map_of_mem) <| θ.span_le fun v m q => by
    choose x m e using m
    exact ⟨_, θ.pure_mem m q, by simp only [push_pure, e]⟩

theorem push_congr {f g : ∀ i, P i →ₗ[A] P' i} (m : s ∈ θ.span E) (h : ∀ᶠ i in θ.filter, ∀ x ∈ E i, f i x = g i x) : push Λ f s = push Λ g s :=
  θ.span_le (N := LinearMap.eqLocus _ _) (fun v m q => funext fun l => LinearMap.congr_fun (θ.congr (h.mono fun i h => by simp [h _ (m ..)])) q) m

theorem push_sum {J : Type} (t : Finset J) (f : J → ∀ i, P i →ₗ[A] P' i) (m : s ∈ θ.span E) : push Λ (∑ j ∈ t, f j) s = ∑ j ∈ t, push Λ (f j) s :=
  induction (p := fun s => push Λ (∑ j ∈ t, f j) s = ∑ j ∈ t, push Λ (f j) s) m (fun v _ q => by simp only [θ.push_pure]; rw [← LinearMap.sum_apply, ← map_sum]; congr; ext; simp) (by simp +contextual [sum_add_distrib])

theorem push_add (f g : ∀ i, P i →ₗ[A] P' i) (m : s ∈ θ.span E) : push Λ (f + g) s = push Λ f s + push Λ g s := by simpa using θ.push_sum univ ![f, g] m

theorem pure_op (v : ∀ i, w i → P i) (m q) : θ.pure v (θ.op m q) = θ.pure (fun i b => ∑ a, m i a b • v i a) q := funext fun l => by
  rw [pure_apply, pure_apply, ← End.mul_apply, ← map_mul]; congr 2; ext; simp [Matrix.mul_apply, mul_comm]

theorem expand (c : Coords J w E) (m : s ∈ θ.span E) : ∑ j, θ.pure (c.vec j) (s (c.cov j)) = s :=
  induction (p := fun s => ∑ j, θ.pure (c.vec j) (s (c.cov j)) = s) m (fun v m q => by simp only [pure_apply, pure_op]; rw [← LinearMap.sum_apply, ← map_sum]; congr; ext i u; simpa using c.sum i _ (m i u))
    (by simp +contextual [sum_add_distrib])

theorem mem_of_push {g : ∀ i, P i →ₗ[A] P' i} (h : ∀ i, ∃ h : P' i →ₗ[A] P i, ∀ x ∈ E i, x + h (g i x) ∈ F i) (m : s ∈ θ.span E) (z : push Λ g s = 0) : s ∈ θ.span F := by
  choose h mem using h
  have := θ.push_mem (f := 1 + fun i => h i ∘ₗ g i) mem m
  rwa [θ.push_add _ _ m, show push Λ (fun i => h i ∘ₗ g i) s = 0 from congrArg (push Λ h) z, add_zero] at this

theorem rel (h : s ∈ θ.span E) (m : J → ∀ i, Matrix (w i) (w i) A) (l : J → ∀ i, w i → Dual A (P i)) (z : ∀ i a, ∀ x ∈ E i, ∑ j, ∑ b, m j i a b * l j i b x = 0) :
    ∑ j, θ.op (m j) (s (l j)) = 0 := induction (p := fun s => ∑ j, θ.op (m j) (s (l j)) = 0) h (fun v h q => by
  simp only [pure_apply, ← End.mul_apply, ← map_mul]
  rw [← LinearMap.sum_apply, ← map_sum]
  exact LinearMap.congr_fun (.trans (congrArg θ.op (funext₃ fun i a b => by simpa [Matrix.sum_apply, Matrix.mul_apply] using z i a _ (h i b))) θ.op.map_zero) q)
  (by simp +contextual [sum_add_distrib])

theorem mem_of_rel (c : Coords J w E) (le : ∀ i, F i ≤ E i) (split : ∀ i, ∃ π : End A _, LinearMap.IsProj (F i) π) (h : s ∈ θ.span E)
    (H : ∀ m : J → ∀ i, Matrix (w i) (w i) A, (∀ i a, ∀ x ∈ F i, ∑ j, ∑ b, m j i a b * c.cov j i b x = 0) → ∑ j, θ.op (m j) (s (c.cov j)) = 0) : s ∈ θ.span F := by
  choose π p using split
  have := θ.expand c (θ.push_mem (f := 1 - π) (fun i x m => sub_mem m (le i ((p i).1 x))) h)
  refine θ.mem_of_push (g := 1 - π) (fun i => ⟨-1, fun x _ => by simpa using (p i).1 x⟩) h (this.symm.trans (sum_eq_zero fun j _ => .trans (congrArg _ ?_) (map_zero _)))
  let m (k i) : Matrix (w i) (w i) A := .of fun a b => -c.cov j i a ((1 - π i) (c.vec k i b))
  have (i a x) (h : x ∈ E i) : ∑ k, ∑ b, m k i a b * c.cov k i b x = -c.cov j i a ((1 - π i) x) := by
    conv_rhs => rw [← c.sum i x h]
    simp [m, mul_comm, -LinearMap.sub_apply]
  simpa [H m fun i a x h => by simp [this i a x (le i h), (p i).2 x h], push] using
    θ.rel h (fun k : Option J => k.elim 1 m) (·.elim (fun i a => c.cov j i a ∘ₗ (1 - π i)) c.cov) fun i a x h => by simp [this i a x h, Matrix.one_apply]

def Kills (c : I → A) : Prop := θ.op (fun i => c i • 1) = 0

variable {θ} in
theorem Kills.span_le {c} (h : θ.Kills c) (le : ∀ᶠ i in θ.filter, ∀ x ∈ E i, ∃ y, x + c i • y ∈ F i) : θ.span E ≤ θ.span F := θ.span_le fun v m q => by
  classical
  obtain ⟨y, le⟩ := skolem.1 (le.mono fun i h => Classical.skolem.1 fun u => h _ (m i u))
  have : θ.pure (fun i u => c i • y i u) q = 0 := by simpa [show θ.op _ = 0 from h, Matrix.one_apply] using (θ.pure_op y (fun i => c i • 1) q).symm
  rw [← add_zero (θ.pure v q), ← this, ← LinearMap.add_apply, ← map_add]
  exact Set.mem_of_eq_of_mem (funext fun l => LinearMap.congr_fun (θ.congr (le.mono fun i h => by simp only [h, ite_true]; rfl)) q)
    (θ.pure_mem (v := fun i u => if v i u + c i • y i u ∈ F i then v i u + c i • y i u else 0) (fun i u => by split_ifs <;> simp [*]) q)

@[simp] theorem span_bot : θ.span (fun i => (⊥ : Submodule A (P i))) = ⊥ := eq_bot_iff.2 <| θ.span_le fun v m q => by simp [show v = 0 from funext₂ m]

variable [BigLength Λ] {r : ℝ}

theorem moduleLength_le (v : ∀ i, β i → P i) (h : ∀ i, E i ≤ .span A (.range (v i))) {k n : ℕ} (le : ∀ᶠ i in θ.filter, k * card (β i) ≤ n * card (w i)) :
    k * moduleLength Λ (θ.span E) ≤ n * moduleLength Λ Q := by
  classical
  obtain ⟨x, hx⟩ := skolem.1 (le.mono fun i le => show ∃ x : Fin n × w i → Fin k → P i, ∀ a, ∀ p ∈ E i, ∃ c : _ → A, ∑ j, c j • x j = Pi.single a p by
    obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := Fin k × β i) (β := Fin n × w i) (by simpa)
    exact ⟨extend e (fun b => Pi.single b.1 (v i b.2)) 0, fun a p m => (Submodule.mem_span_range_iff_exists_fun A).1 <|
      Submodule.span_mono (by rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩; exact ⟨e (a, b), e.injective.extend_apply ..⟩)
        (Submodule.apply_mem_span_image_of_mem_span (.single A (fun _ => P i) a) (h i m))⟩)
  let f : (Fin n → Q) →ₗ[Λ] Fin k → Fun A Q w P := .pi fun a => ∑ j, θ.pure (fun i u => x i (j, u) a) ∘ₗ .proj j
  have : Submodule.pi .univ (fun _ => θ.span E) ≤ f.range := Submodule.iSup_map_single.ge.trans <| iSup_le fun a => Submodule.map_le_iff_le_comap.2 <| θ.span_le fun p m q => by
    obtain ⟨c, e⟩ := skolem.1 (hx.mono fun i h => Classical.skolem.1 fun u => h a _ (m i u))
    refine ⟨fun j => θ.op (fun i => .of fun a b => c i b (j, a)) q, funext fun b => ?_⟩
    trans θ.pure (fun i u => (Pi.single a (p i u) : _ → P i) b) q
    · simp only [f, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, pure_op]
      rw [← LinearMap.sum_apply, ← map_sum]
      exact funext fun l => LinearMap.congr_fun (θ.congr (e.mono fun i e => by simp [← e, Fintype.sum_prod_type])) q
    · by_cases e : b = a <;> simp [e, show (fun i (_ : w i) => (0 : P i)) = 0 from rfl]
  simpa [mlen_pi_eq_sum₂, moduleLength_pi₂] using (moduleLength_mono this).trans (moduleLength_range_le f)

theorem mul_mlen_le_mul_mlen_span [∀ i, DecidableEq (β i)] (v : ∀ i, β i → P i) (l : ∀ i, β i → Dual A (P i)) (mem : ∀ i b, v i b ∈ E i) (dual : ∀ i a b, l i a (v i b) = if a = b then 1 else 0)
    {k n : ℕ} (le : ∀ᶠ i in θ.filter, n * card (w i) ≤ k * card (β i)) : n * moduleLength Λ Q ≤ k * moduleLength Λ (θ.span E) := by
  obtain ⟨x, hx⟩ := skolem.1 (le.mono fun i le => show ∃ x : Fin n × w i → Fin k → Dual A (P i) × E i, ∀ b c, ∑ a, (x b a).1 (x c a).2 = if b = c then 1 else 0 by
    obtain ⟨e⟩ := Embedding.nonempty_of_card_le (β := Fin k × β i) (α := Fin n × w i) (by simpa)
    refine ⟨fun b a => (if (e b).1 = a then l i (e b).2 else 0, if a = (e b).1 then ⟨_, mem i (e b).2⟩ else 0), fun b c => ?_⟩
    rw [Fintype.sum_eq_single (e c).1 (by simp +contextual)]
    simp [DFunLike.ite_apply, dual, ← e.injective.eq_iff (a := b), Prod.ext_iff (x := e b), ite_and, -EmbeddingLike.apply_eq_iff_eq])
  let f : (Fin k → Fun A Q w P) →ₗ[Λ] Fin n → Q := .pi fun j => ∑ a, .proj (fun i u => (x i (j, u) a).1) ∘ₗ .proj (φ := fun _ => Fun A Q w P) a
  have : ⊤ ≤ (Submodule.pi .univ fun _ => θ.span E).map f := (LinearMap.iSup_range_single ..).ge.trans <| iSup_le fun j => Set.range_subset_iff.2 fun q =>
    ⟨fun a => θ.pure (fun i u => (x i (j, u) a).2.1) q, fun a _ => θ.pure_mem (by simp) q, funext fun b => by
      simp only [f, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, pure_apply]
      rw [← LinearMap.sum_apply, ← map_sum, θ.congr (n := if b = j then 1 else 0) (hx.mono fun i e => by ext; split_ifs <;> simp [Matrix.sum_apply, Matrix.one_apply, *])]
      split_ifs <;> simp [*]⟩
  simpa [mlen_pi_eq_sum₂, moduleLength_pi₂] using (moduleLength_congr Submodule.topEquiv).ge.trans ((moduleLength_mono this).trans (moduleLength_map_le f _))

variable (one : moduleLength Λ Q = 1) (pos : ∀ i, 0 < card (w i)) {d : I → ℕ} (lim : Tendsto (fun i => (d i / card (w i) : ℝ)) θ.filter (𝓝 r))
include one pos lim

theorem realLength_le (v : ∀ i, β i → P i) (h : ∀ i, E i ≤ .span A (.range (v i))) (le : ∀ᶠ i in θ.filter, card (β i) ≤ d i) :
    FinLen Λ (θ.span E) ∧ rlen Λ (θ.span E) ≤ r := by
  have nn : 0 ≤ r := ge_of_tendsto' lim fun _ => by positivity
  have (k : ℕ) : k * moduleLength Λ (θ.span E) ≤ (⌊k * r⌋₊ + 1 : ℕ) := (θ.moduleLength_le v h <| ((lim.const_mul (k : ℝ)).eventually_le_const (Nat.lt_floor_add_one _)).mp <| le.mono fun i le l => by
    rw [mul_div_assoc', div_le_iff₀ (mod_cast pos i)] at l; exact (Nat.mul_le_mul_left k le).trans (mod_cast l)).trans (by rw [one, mul_one])
  refine ⟨⟨ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (by simpa only [Nat.cast_one, one_mul] using this 1)⟩, ge_of_tendsto
    (add_zero r ▸ (tendsto_one_div_atTop_nhds_zero_nat.const_add r)) ((eventually_gt_atTop 0).mono fun k p => ?_)⟩
  have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (this k)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_succ] at this
  unfold rlen; field_simp
  linarith [Nat.floor_le (mul_nonneg k.cast_nonneg nn)]

theorem le_rlen_span_of_dual [∀ i, DecidableEq (β i)] [fin : FinLen Λ (θ.span E)] (v : ∀ i, β i → P i) (l : ∀ i, β i → Dual A (P i)) (mem : ∀ i b, v i b ∈ E i)
    (dual : ∀ i a b, l i a (v i b) = if a = b then 1 else 0) (le : ∀ᶠ i in θ.filter, d i ≤ card (β i)) : r ≤ rlen Λ (θ.span E) := le_of_forall_rat_lt_imp_le fun x lt => by
  obtain h | h := le_total x 0
  · exact (Rat.cast_nonpos.2 h).trans realLength_nonneg
  lift x to ℚ≥0 using h
  have d : (0 : ℝ) < x.den := mod_cast x.den_pos
  rw [Rat.cast_nnratCast, NNRat.cast_def] at lt ⊢
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) fin.1) <| θ.mul_mlen_le_mul_mlen_span (k := x.den) (n := x.num) v l mem dual <| (lim.eventually_const_le lt).mp <| le.mono fun i le l => by
    rw [div_le_div_iff₀ d (mod_cast pos i), mul_comm _ (x.den : ℝ)] at l; exact le_trans (mod_cast l) (Nat.mul_le_mul_left _ le)
  simpa [div_le_iff₀' d, one, rlen] using this

end Action
end GaussianVarieties.Fibre
