import Gln.GaussianModel.MaassForms.AdicConstants.Tensor

noncomputable section
namespace Maass.Adic
open Filter Topology Matrix GaussianFoundations Set Module
open scoped Kronecker

variable {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] {ι κ : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
  {P Q S : Cond E ι} {k : Lin} [Tensor k] [Complete k] (𝒜 : Adic σ E k) (R : Chart ι)

@[simp] theorem bounded_const {m n : Type} [Fintype m] [Fintype n] (a : Matrix m n E) : Bounded fun _ : σ => a :=
  bounded_iff.2 (.of_le (.of_forall fun _ => norm_le_pi_norm fun p : m × n => a p.1 p.2))

theorem IsCond.linear (h : IsCond P) (f : ∀ i, (κ i → E) →ₗ[E] ι i → E) (m : ∀ x, Moderate x → Moderate fun i => f i (x i)) :
    IsCond fun x => P fun i => f i (x i) := by
  classical simpa using h.comp (bounded_of_forall (a := fun i => (f i).toMatrix') (by simpa using m))

theorem IsCond.pull (h : IsCond P) (e : ∀ i, ι i → κ i) : IsCond fun x => P fun i u => x i (e i u) :=
  h.linear (fun i => .funLeft E E (e i)) fun _ m => m.comp e

private theorem row (T : Chart fun _ : σ => Bool) (d : Disjoint R.sites T.sites) (full : 𝒜.top T = ⊤) (h : IsCond P) (b : Matrix Bool Bool E) (z : b false = 0) :
    let C : Cond E fun i => ι i × Bool := fun x => P fun i u => b true ⬝ᵥ fun v => x i (u, v)
    IsCond C ∧ 𝒜.ker (R.tens T d) C = 𝒜.top R ⊓ (𝒜.op T fun _ => b).preimage (𝒜.ker R P) := by
  intro C
  obtain ⟨a, ba, h⟩ := h
  have bb := bounded_const (σ := σ) b
  have same x (m : Moderate x) : Kills (fun i => a i ⊗ₖ b) x ↔ C x := by
    obtain ⟨D, bb⟩ := bb
    refine .trans ?_ (h _ (m.mono D (bb.mono fun _ h _ p l _ => norm_dotProduct_le (Real.exp_nonneg _) p.le (h true) fun _ => l _))).symm
    simp [Kills, Null, kronecker_mulVec_apply, z, ← Pi.zero_def, Real.exp_nonneg]
  refine ⟨(isCond_kills (ba.kronecker bb)).congr same, ?_⟩
  rw [← ker_congr _ _ same, ker_congr _ _ h, ker_kills _ _ (ba.kronecker bb), op_kronecker _ _ _ _ ba bb, top_tens, full, ker_kills _ _ ba]
  ext x; simp +contextual [op_mem 𝒜 T _ (On.compl (on_top 𝒜 R) (by simpa using d.symm))]

theorem rk_ker_equiv (e : ∀ i, κ i ≃ ι i) {P : Cond E κ} (h : IsCond P) : rk (𝒜.ker R fun x => P fun i u => x i (e i u)) = rk (𝒜.top R) * share P := by
  have := rk_ker 𝒜 (R.comap fun i => (e i).toEmbedding) h
  rwa [ker_comap _ _ _ h, top_comap, ker_eq_top _ _ fun _ _ _ => .of_forall fun i u => (u.2 ((e i).surjective _)).elim, inf_eq_right.2 (ker_le_top ..)] at this

private theorem rk_pair {e : Bool → Bool → k.Map Unit Unit} {T} (on : (On T).HasMap (e true true)) (sum : ∀ x, e true true x + e false false x = x)
    (mul : ∀ u v u' v' x, e u v (e u' v' x) = if v = u' then e u v' x else 0) {X} (o : On Tᶜ X) :
    rk X = 2 * rk (((e true true).pair (e true false)).preimage X) := by
  set f := (e true true).pair (e true false)
  have inj : Function.Injective f := fun x y h => by
    obtain ⟨a, b⟩ : e true true x = _ ∧ e true false x = _ := Sum.elim_eq_iff.1 (by simpa [f] using h)
    simpa [mul, sum] using congr(e true true $a + e false true $b)
  have range : f.range = (e true true).range.pow _ := by
    refine le_antisymm (Lin.Map.image_le_iff.2 fun x _ => ?_) fun x m => ?_
    · simpa [f] using fun _ => ⟨e true false x, (mul ..).trans (by simp)⟩
    choose y _ k using fun u => Lin.Map.mem_image.1 (Lin.Sub.mem_pow.1 m u)
    exact Lin.Map.mem_image.2 ⟨e true true (y (.inl ())) + e false true (y (.inr ())), trivial, by
      simp only [f, Lin.Map.pair_apply]; simp only [map_add, mul]; ext (_ | _) <;> simp [k]⟩
  have rank {X} (h : On Tᶜ X) : rk (f.preimage X) = rk X * rk (e true true).range := by
    rw [← f.rk_image_eq _ inj, f.image_preimage, range, inf_comm, rk_inf_pow (On.indep_compl (on.image (Class.top _)) h).symm]
  have half : 1 = 2 * rk (e true true).range := by simpa using rank (Class.top _)
  rw [rank o]; linear_combination rk X * half

theorem rk_sup_inf (hP : IsCond P) (hQ : IsCond Q) (hS : IsCond S) :
    rk ((𝒜.ker R P ⊔ 𝒜.ker R Q) ⊓ 𝒜.ker R S) + rk (𝒜.ker R P ⊓ 𝒜.ker R Q) = 2 * rk (𝒜.top R) * share (ι := fun i => ι i ⊕ ι i) fun x =>
      P (fun i u => x i (.inl u)) ∧ Q (fun i u => x i (.inr u)) ∧ S fun i u => x i (.inl u) + x i (.inr u) := by
  obtain ⟨T, d, full⟩ := exists_chart (ι := fun _ => Bool) 𝒜 (.const _) (.of_forall fun _ => ⟨true⟩) R.sites.countable_toSet
  have o P := On.compl (on_ker 𝒜 R P) d.symm
  have top := On.compl (on_top 𝒜 R) d.symm
  rw [Finset.disjoint_coe] at d
  obtain ⟨e, he⟩ : ∃ e : Bool → Bool → k.Map Unit Unit, ∀ u v, (𝒜.op T fun _ => single u v 1) = e u v := ⟨_, fun _ _ => rfl⟩
  have mul u v u' v' x : e u v (e u' v' x) = if v = u' then e u v' x else 0 := by split_ifs with h <;> simp [← he, op_op, h]
  have sum x : e true true x + e false false x = x := by
    rw [← he, ← he, ← Lin.Map.add_apply, ← op_add _ _ (by simp) (by simp), ← Fintype.sum_bool fun u => single u u (1 : E), sum_single_one, op_one]; simp [full]
  obtain ⟨cp, kp⟩ := row 𝒜 R T d full hP (single true true 1) (by ext; simp)
  obtain ⟨cq, kq⟩ := row 𝒜 R T d full hQ (single true false 1) (by ext; simp)
  obtain ⟨cs, ks⟩ := row 𝒜 R T d full hS (single true true 1 + single true false 1) (by ext; simp)
  simp [dotProduct, op_add, he] at cp kp cq kq cs ks
  have main := rk_ker_equiv 𝒜 (R.tens T d) (κ := fun i => ι i ⊕ ι i)
    (fun i => ⟨Sum.elim (·, true) (·, false), fun u => bif u.2 then .inl u.1 else .inr u.1, by rintro (_ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩)
    (P := fun x => P (fun i u => x i (.inl u)) ∧ Q (fun i u => x i (.inr u)) ∧ S fun i u => x i (.inl u) + x i (.inr u))
    ((hP.pull _).and ((hQ.pull _).and (hS.linear (fun _ => .funLeft E E Sum.inl + .funLeft E E Sum.inr) fun _ m => (m.comp _).add (m.comp _))))
  simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr] at main
  rw [ker_and _ _ cp (cq.and cs), ker_and _ _ cq cs, kp, kq, ks, top_tens, full, inf_top_eq] at main
  let X := (𝒜.ker R P).prod (𝒜.ker R Q) ⊓ (𝒜.ker R S).comap (.fst + .snd)
  have left := rk_exact (.fst + .snd) X
  rw [Lin.Sub.map_inf_comap, ← Lin.Sub.sup_eq_map, inf_assoc, inf_eq_right.2 (Lin.Sub.comap_mono (.fst + .snd) (bot_le (a := 𝒜.ker R S)))] at left
  have pair := rk_exact (.fst + .snd) ((𝒜.ker R P).prod (𝒜.ker R Q))
  rw [← Lin.Sub.sup_eq_map, rk_prod, ← rk_sup_add_inf (𝒜.ker R P)] at pair
  refine Eq.trans (b := rk X) (by linarith) ?_
  rw [mul_assoc, ← main, rk_pair (he .. ▸ on_op 𝒜 T _) sum mul (by unfold X; in_class)]
  congr 2; ext x
  suffices e true true x ∈ 𝒜.ker R P → e true false x ∈ 𝒜.ker R Q → x ∈ 𝒜.top R by simp [X]; clear * - this; tauto
  have k u v {x} := he u v ▸ op_mem (x := x) 𝒜 T (fun _ => single u v 1) top
  exact fun p q => by simpa [mul, sum] using add_mem (k true true (ker_le_top _ _ _ p)) (k false true (ker_le_top _ _ _ q))

end Maass.Adic
