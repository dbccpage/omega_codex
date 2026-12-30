import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.MatrixLength
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.QuotientChart

noncomputable section
namespace SteinbergForms.Twigs.Stage
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {G : DimGroup} {ι κ α a b c : Type} [Fintype ι] [Fintype κ] [Fintype a] [Fintype b] [Fintype c] {X : Stage G ι} {U : Set Site} {V C : ℝ}
  {B B' D : X.Seq Unit} {R : X.Root}

variable (X) in
structure Pad where
  ev (i : ℕ) : Gen (X.E i)
  (space ker : X.Seq Unit)
  n : ℕ → ℕ
  chart (i : ℕ) : IsChart (X.vars i).field (ev i) (space i) (ker i) (n i)
  const (i : ℕ) : (X.vars i).const (space i)
  field (i : ℕ) : (X.vars i).field (ker i)
  tendsto : Tendsto (fun i => n i * exc (space i) (ker i)) X.𝒰 (𝓝 1)

def forms (ev : ∀ i, Gen (X.E i)) (B : X.Seq Unit) : AddSubgroup (Op X.Big) :=
  (AddSubgroup.pi .univ fun i => sec (X.vars i).const (ev i) (B i)).map (limOp X.𝒰).toAddMonoidHom

set_option linter.unusedSectionVars false

theorem mem_forms {ev x} : x ∈ forms ev B ↔ ∃ y, (∀ i, y i ∈ sec (X.vars i).const (ev i) (B i)) ∧ limOp X.𝒰 y = x := by simp [forms, AddSubgroup.mem_pi]

theorem forms_mono {ev} (l : ∀ i, B i ≤ B' i) : forms ev B ≤ forms ev B' := fun _ h => mem_forms.2 ((mem_forms.1 h).imp fun _ h => ⟨fun i => sec_mono (l i) (h.1 i), h.2⟩)

namespace Pad
variable (P Q : X.Pad)

def sites : Set Site := ⋃ i, (P.ev i).sites

theorem countable : P.sites.Countable := Set.countable_iUnion fun _ => Gen.countable _

theorem subset (i) : (P.ev i).sites ⊆ P.sites := Set.subset_iUnion_of_subset i le_rfl

theorem on_space (i) : On P.sites (P.space i) := On.mono (P.chart i).on.1 (P.subset i)

theorem on_ker (i) : On P.sites (P.ker i) := On.mono (P.chart i).on.2 (P.subset i)

theorem eventually_pos : ∀ᶠ i in X.𝒰, (0 : ℝ) < P.n i := (P.tendsto.eventually_const_lt one_pos).mono fun _ h => pos_of_mul_pos_left h (exc_nonneg ..)

@[simps] def mul (d : Disjoint P.sites Q.sites) : X.Pad :=
  ⟨P.ev * Q.ev, fun i => P.space i ⊓ Q.space i, fun i => P.ker i ⊔ Q.ker i, fun i => P.n i * Q.n i,
    fun i => (P.chart i).mul (Q.chart i) (d.mono (P.subset i) (Q.subset i)), fun i => Class.inf _ (P.const i) (Q.const i),
    fun i => Class.sup _ (P.field i) (Q.field i), by
      simpa [excess_inf_sup_of_on_compl₂ (P.on_space _) (P.on_ker _) (On.compl (Q.on_space _) d) (On.compl (Q.on_ker _) d), mul_mul_mul_comm] using P.tendsto.mul Q.tendsto⟩

@[simp] theorem sites_mul (d) : (P.mul Q d).sites = P.sites ∪ Q.sites := Set.iUnion_union_distrib ..

@[simps] def prod (P : α → X.Pad) (d : Pairwise fun a b => Disjoint (P a).sites (P b).sites) (s : Finset α) : X.Pad :=
  ⟨fun i => ∏ a ∈ s, (P a).ev i, fun i => s.inf (P · |>.space i), fun i => s.sup (P · |>.ker i), fun i => ∏ a ∈ s, (P a).n i,
    fun i => .prod (P · |>.chart i) (fun _ _ n => (d n).mono (subset ..) (subset ..)) s, fun i => Class.finsetInf _ fun a _ => (P a).const i,
    fun i => Class.finsetSup _ fun a _ => (P a).field i, by
      simpa [excess_prod₂ d (P · |>.on_space _) (P · |>.on_ker _), prod_mul_distrib] using tendsto_finsetProd s fun a _ => (P a).tendsto⟩

@[simp] theorem sites_prod (P : α → X.Pad) (d s) : (prod P d s).sites = ⋃ a ∈ s, (P a).sites := by ext; simp [sites, Gen.sites_prod]; grind

@[simps] def move (g : Equiv.Perm Site) : X.Pad :=
  ⟨fun i => g • P.ev i, fun i => perm g (P.space i), fun i => perm g (P.ker i), P.n, fun i => (P.chart i).smul g, by simp [P.const], by simp [P.field],
    by simpa using P.tendsto⟩

@[simp] theorem sites_move (g) : (P.move g).sites = g '' P.sites := Set.image_iUnion.symm

variable {P Q} {x y : Op X.Big}

theorem smul_mem (g) (h : x ∈ forms P.ev B) : g • x ∈ forms (P.move g).ev fun i => perm g (B i) :=
  have ⟨_, h, e⟩ := mem_forms.1 h
  mem_forms.2 ⟨_, fun i => smul_mem_sec g (h i), Op.graph_inj.1 (by simp [← e, graph_limOp])⟩

theorem field_of_mem (h : x ∈ forms P.ev B) : X.field x.graph :=
  have ⟨_, h, e⟩ := mem_forms.1 h
  e ▸ mem_limOp fun i => (AddSubgroup.closure_le (ops (X.vars i).field.toClass).toAddSubgroup).2
    (Set.mul_subset_iff.2 fun e m _ k => op_mul ((P.chart i).field e m) ((X.vars i).const_le k.1)) (h i)

theorem exists_off (h : x ∈ forms P.ev B) (u : U.Countable) (d : Disjoint U P.sites) (o : On Uᶜ x.graph) (b : ∀ i, On P.sites (B i)) :
    ∃ y, (∀ i, y i ∈ sec (X.vars i).const (P.ev i) (B i) ∧ On Uᶜ (y i).graph) ∧ limOp X.𝒰 y = x := by
  obtain ⟨y, h, e⟩ := mem_forms.1 h
  obtain ⟨W, l, w, o⟩ := On.exists_countable o
  obtain ⟨Z, z, q⟩ := Site.exists_large (eventually_countable_forall.2 fun i => eventually_on (y i).graph)
  obtain ⟨g, f, j⟩ := exists_perm_disjoint (P.countable.union w) z u (by sites)
  refine ⟨(g • y ·), fun i => ⟨?_, by simpa using On.compl (On.image (q i) g) j⟩, Op.graph_inj.1 (.trans (by simp [← e, graph_limOp]) (On.fixed (On.inr o) f))⟩
  simpa only [Gen.smul_eq fun s m => f s (.inl (P.subset i m)), On.fixed (On.inl (b i)) f] using smul_mem_sec g (h i)

theorem mul_mem (h : x ∈ forms P.ev B) (k : y ∈ forms Q.ev B') (d : Disjoint P.sites Q.sites) (o : On Q.sitesᶜ x.graph) (b : ∀ i, On P.sites (B i))
    (b' : ∀ i, On (Q.ev i).sites (B' i)) : x * y ∈ forms (P.ev * Q.ev) fun i => B i ⊓ B' i := by
  obtain ⟨s, m, rfl⟩ := exists_off h Q.countable d.symm o b
  obtain ⟨t, n, rfl⟩ := mem_forms.1 k
  exact mem_forms.2 ⟨s * t, fun i => (P.chart i).mul_mem (m i).1 (n i) (d.mono (P.subset i) (Q.subset i)) (On.mono (m i).2 (by simpa using Q.subset i))
    (On.compl (b i) (d.symm.mono_left (Q.subset i))) (b' i), map_mul ..⟩

variable (P)

def read {i} (ξ : Matrix (a × Fin (P.n i)) b (Op (X.E i))) : Matrix a b (Op (X.E i)) := .of fun p q => ∑ r, (P.chart i).exists_index.choose r * ξ (p, r) q

theorem read_mem {i} {ξ : Matrix (a × Fin (P.n i)) b _} {B} (k : ∀ p q, (X.vars i).const (ξ p q).graph) (l : (mat ξ).range ≤ B.pow _) (p q) :
    P.read ξ p q ∈ sec (X.vars i).const (P.ev i) B :=
  (mem_sec (P.chart i).exists_index.choose_spec.1).2 ⟨_, fun _ => ⟨k .., range_le_pow.1 l ..⟩, rfl⟩

theorem ker_read {i} {ξ : Matrix (a × Fin (P.n i)) b _} (l : (mat ξ).range ≤ (P.space i).pow _) : (mat (P.read ξ)).ker = (mat ξ).preimage ((P.ker i).pow _) := by
  ext v
  have h (p) := (P.chart i).exists_index.choose_spec.2 (fun r => mat ξ v (p, r)) (mem_pow.2 fun r => mem_pow.1 (l (Lin.Map.mem_image.2 ⟨v, trivial, rfl⟩)) _)
  simpa [read, funext_iff, sum_comm (s := univ (α := b))] using forall_congr' h

structure Gives (U : Set Site) (ξ : ∀ i, Matrix (a × Fin (P.n i)) b (Op (X.E i))) (x : Matrix a b (Op X.Big)) : Prop where
  const (i p q) : (X.vars i).const (ξ i p q).graph
  off (i p q) : On Uᶜ (ξ i p q).graph
  le (i) : (mat (ξ i)).range ≤ (P.space i).pow _
  eq : limMat X.𝒰 (P.read <| ξ ·) = x

variable {P} {x : Matrix a b (Op X.Big)} {ξ : ∀ i, Matrix (a × Fin (P.n i)) b (Op (X.E i))}

theorem exists_gives (h : ∀ p q, x p q ∈ forms P.ev B) (u : U.Countable) (d : Disjoint U P.sites) (o : ∀ p q, On Uᶜ (x p q).graph)
    (k : ∀ i, On P.sites (B i)) (l : ∀ i, B i ≤ P.space i) : ∃ ξ, P.Gives U ξ x ∧ ∀ i, (mat (ξ i)).range ≤ (B i).pow _ := by
  choose y m e using fun p q => exists_off (h p q) u d (o p q) k
  choose ξ n s using fun i p q => exists_of_mem_sec (P.chart i).exists_index.choose_spec.1 (m p q i).1 u (d.mono_right (P.subset i)) (m p q i).2
    (On.compl (k i) d)
  have r (i) : (mat (.of fun (p : a × _) q => ξ i p.1 q p.2)).range ≤ (B i).pow _ := range_le_pow.2 fun _ _ => (n ..).2.1
  exact ⟨_, ⟨fun _ _ _ => (n ..).1, fun _ _ _ => (n ..).2.2, fun i => (r i).trans (by grw [l]), by ext1; simp [limMat, read, s, e]⟩, r⟩

theorem exists_range {Y : ∀ i, (X.E i).Sub (a × Fin (P.n i))} (u : U.Countable) (k : ∀ i, (X.vars i).const (Y i) ∧ On Uᶜ (Y i) ∧ Y i ≤ (P.space i).pow _) :
    ∃ (ξ : _) (x : Matrix a b _), P.Gives U ξ x ∧ ∀ i, (mat (ξ i)).range ≤ Y i ∧ (rk (Y i) ≤ Nat.card b → (mat (ξ i)).range = Y i) := by
  have (i : ℕ) : ∃ ξ : Matrix _ b _, ((mat ξ).range ≤ Y i ∧ (rk (Y i) ≤ Nat.card b → (mat ξ).range = Y i)) ∧
      ∀ p q, (X.vars i).const (ξ p q).graph ∧ On Uᶜ (ξ p q).graph := by
    by_cases l : rk (Y i) ≤ Nat.card b
    · exact (exists_mat_range (X.vars i).rich u (k i).1 (k i).2.1 l).imp fun _ h => ⟨⟨h.1.le, fun _ => h.1⟩, h.2⟩
    exact ⟨0, ⟨by simp, (absurd · l)⟩, by simp⟩
  choose ξ r m using this
  exact ⟨ξ, _, ⟨fun _ _ _ => (m ..).1, fun _ _ _ => (m ..).2, fun i => (r i).1.trans (k i).2.2, rfl⟩, r⟩

namespace Gives
variable (h : P.Gives U ξ x)
include h

theorem mem (l : ∀ i, (mat (ξ i)).range ≤ (B i).pow _) (p q) : x p q ∈ forms P.ev B := h.eq ▸ mem_forms.2 ⟨_, fun i => P.read_mem (h.const i) (l i) p q, rfl⟩

theorem on (d : Disjoint U P.sites) (p q) : On Uᶜ (x p q).graph := h.eq ▸ on_limOp (.of_forall fun i => by
  simp only [read, Matrix.of_apply]
  exact op_sum fun r => op_mul (On.compl ((P.ev i).on ((P.chart i).exists_index.choose_spec.1.le ⟨r, rfl⟩)) (d.mono_right (P.subset i))) (h.off i (p, r) q))

theorem ker : (mat x).ker = ulim X.𝒰 fun i => (mat (ξ i)).preimage ((P.ker i).pow _) := by simp [← h.eq, mat_limMat, ← P.ker_read (h.le _)]

theorem tendsto_quotRank_range_matrixRank : Tendsto (fun i => exc (mat (ξ i)).range ((P.ker i).pow _)) X.𝒰 (𝓝 (marking₂ x)) := by
  simp only [marking₂, Lin.Map.rk_image, h.ker, ← excess_preimage₃, ← ultralimit_top₂ (𝒰 := X.𝒰) (K := X.E)]; exact tendsto_exc_ultralimit ..

end Gives

theorem exists_form (u : U.Countable) (d : Disjoint U P.sites) (k : ∀ i, (X.vars i).const (B i) ∧ On Uᶜ (B i) ∧ B i ≤ P.space i) (l : C ≤ 1)
    (h : ∀ᶠ i in X.𝒰, C ≤ P.n i * exc (B i) (P.ker i)) : ∃ x ∈ forms P.ev B, On Uᶜ x.graph ∧ C ≤ ‖x‖ := by
  choose Y c o s r e using fun i => exists_general_off (N := (B i).pow (Unit × Fin (P.n i))) (X.vars i).rich u ((X.vars i).le_old (Class.pow _ (P.field i)))
    (Class.pow _ (k i).1) (Class.pow _ (On.compl (P.on_ker i) d)) (Class.pow _ (k i).2.1) (le_min zero_le_one (rk_nonneg _)) (min_le_right ..)
  obtain ⟨ξ, x, g, m⟩ := exists_range (b := Unit) u fun i => ⟨c i, o i, (s i).trans (by grw [(k i).2.2])⟩
  refine ⟨_, g.mem (fun i => (m i).1.trans (s i)) () (), g.on d .., matrixRank_unit_eq_norm x ▸ ge_of_tendsto g.tendsto_quotRank_range_matrixRank (h.mono fun i h => ?_)⟩
  rw [(m i).2 (by simp [r]), e, min_assoc, min_eq_right (excess_le_rk₂ ..), excess_pow₄]; simpa [l]

variable (P R D) in
structure Tied : Prop where
  disjoint : Disjoint R.sites P.sites
  const : ∀ᶠ i in X.𝒰, (X.vars i).const (D i)
  thin (i : ℕ) {ε : ℝ} : 0 < ε → ∃ A, On R.sitesᶜ A ∧ exc A (P.ker i) ≤ ε ∧ ∀ᶠ β in thins G ι, D i ≤ A ⊔ (X.vars i).K (R.tuple i) β

variable (P R D V) in
structure Sees : Prop extends P.Tied D R where
  nonneg : 0 ≤ V
  sees {ε : ℝ} : 0 < ε → ∀ᶠ i in X.𝒰, ∀ᶠ β in thins G ι, (X.vars i).Sees (R.tuple i) β ((R.tuple i).space ⊓ P.space i) (P.ker i) (D i) (V + ε) (ε / P.n i)

theorem Tied.share_le (t : P.Tied D R) (i) {ε : ℝ} (p : 0 < ε) : ∀ᶠ β in thins G ι, ∀ Y ≤ (R.tuple i).space.pow κ, Y ≤ (D i).pow κ →
    (X.vars i).share (R.tuple i) β Y ((P.ker i).pow κ) ≤ ε := by
  obtain ⟨δ, d, e⟩ := exists_pos_mul_lt p (Nat.card κ * (R.tuple i).unit)
  obtain ⟨A, o, n, h⟩ := t.thin i d
  filter_upwards [h] with β h Y l k
  have := (R.tuple i).unit_pos
  grw [Vars.share_le_add _ _ (Class.pow _ (Root.off o)) (Class.pow _ (Root.off (On.compl (P.on_ker i) t.disjoint))) l,
    Vars.share_of_le _ _ _ (by grw [k, h, pow_sup]), excess_pow₄, n]
  linarith

theorem Gives.image (h : P.Gives R.sites ξ x) (i) : (mat (ξ i)).image ((R.tuple i).space.pow b) = (mat (ξ i)).range ⊓ (R.tuple i).space.pow _ := by
  rw [← image_inf_pow (On.indep_compl (Tuple.on_space _) (Root.off (hasMap_mat (h.off i)))).symm .top_left, top_inf_eq]

theorem Tied.le_Γ (t : P.Tied D R) (h : P.Gives R.sites ξ x) :
    (ulim X.𝒰 fun i => (mat (ξ i)).preimage ((D i).pow _) ⊓ (R.tuple i).space.pow b) ≤ R.Γ (mat x).ker := by
  have o (i) := hasMap_mat (h.off i)
  have k (i) : On R.sitesᶜ ((P.ker i).pow (a × Fin (P.n i))) := Class.pow _ (On.compl (P.on_ker i) t.disjoint)
  rw [h.ker, R.le_sections fun i => (o i).preimage (k i)]
  refine fun ε p => t.const.mono fun i c => (t.share_le (κ := a × Fin (P.n i)) i p).mono fun β s =>
    ⟨_, Class.inf _ ((hasMap_mat (h.const i)).preimage (Class.pow _ c)) (Class.pow _ (R.const_tuple i)), inf_le_right, ?_⟩
  rw [excess_self₃, zero_add, Vars.share_preimage _ _ (Root.off (o i)) (Root.off (k i)), inf_comm, Lin.Map.image_inf_preimage, h.image]
  exact s _ (inf_le_of_left_le inf_le_right) inf_le_right

theorem Gives.tendsto_excess₂ (h : P.Gives R.sites ξ x) (D : X.Seq Unit) : Tendsto (fun i => exc ((mat (ξ i)).range ⊓ (R.tuple i).space.pow _) ((D i).pow _)) X.𝒰
    (𝓝 (exc (R.space.pow b) (ulim X.𝒰 fun i => (mat (ξ i)).preimage ((D i).pow _) ⊓ (R.tuple i).space.pow b))) := by
  rw [Root.space, ← ultralimit_pow]
  exact (tendsto_exc_ultralimit ..).congr fun i => by rw [excess_inf_eq_of_le₂ le_rfl, excess_preimage₃, h.image]

theorem exists_smul (R : X.Root) (d : Disjoint R.sites P.sites) (k : ∀ i, On P.sites (B i)) (m : ∀ p q, x p q ∈ forms P.ev B) (f : Matrix c a (Op X.Big)) :
    ∃ g : Equiv.Perm Site, (∀ p q, g • x p q ∈ forms P.ev B) ∧ (∀ p q, On R.sitesᶜ (g • x p q).graph) ∧ ∀ p q, On R.sitesᶜ (g • f p q).graph := by
  obtain ⟨Z, z, o⟩ := exists_on_family (Sum.elim (fun p : a × b => (x p.1 p.2).graph) fun p : c × a => (f p.1 p.2).graph)
  obtain ⟨g, e, j⟩ := exists_perm_disjoint P.countable z R.countable d
  refine ⟨g, fun p q => ?_, by simpa using fun p => On.compl (On.image (o p) g) j⟩
  simpa only [move, On.fixed (k _) e, Gen.smul_eq fun s m => e s (P.subset _ m)] using smul_mem g (m p q)

theorem Tied.len_le (t : P.Tied D R) (m : ∀ p q, x p q ∈ forms P.ev B) (k : ∀ i, On P.sites (B i)) (l : ∀ i, B i ≤ P.space i)
    (e : ∀ᶠ i in X.𝒰, P.n i * exc (B i ⊓ (R.tuple i).space) (D i) ≤ C) : R.len x * R.unit ≤ Fintype.card a * C := by
  obtain ⟨g, m, o, -⟩ := exists_smul R t.disjoint k m (0 : Matrix a a _)
  obtain ⟨ξ, h, r⟩ := exists_gives (x := x.map (g • ·)) m R.countable t.disjoint o k l
  grw [← R.len_smul g, R.len_eq (f := x.map (g • ·)) o, div_mul_cancel₀ _ R.unit_pos.ne', ← t.le_Γ h]
  refine le_of_tendsto (h.tendsto_excess₂ D) (e.mono fun i e => ?_)
  grw [r, ← ShareLe.pow_inf, excess_pow₄, ← e]; simp [mul_assoc]

namespace Sees
variable (s : P.Sees V D R)
include s

theorem excess_sections_quotient_le (h : P.Gives R.sites ξ x) {A} (o : On R.sitesᶜ A) :
    exc (R.Γ A) (ulim X.𝒰 fun i => (mat (ξ i)).preimage ((D i).pow _) ⊓ (R.tuple i).space.pow b) ≤ V * (exc A (mat x).ker * R.unit) := by
  have q (i) := hasMap_mat (h.off i)
  have k (i) : On R.sitesᶜ ((P.ker i).pow (a × Fin (P.n i))) := Class.pow _ (On.compl (P.on_ker i) s.disjoint)
  rw [h.ker]
  refine (Stars.le_of_forall_near (fun ε p => R.excess_sections_ultralimit_le (V := V + ε) (e := Nat.card a * ε) o (fun i => (q i).preimage (k i)) (add_nonneg s.nonneg p.le) ?_)
    (by fun_prop)).trans_eq (by simp only [add_zero, mul_zero])
  filter_upwards [s.sees p] with i e
  filter_upwards [e, thins_pos] with β e z Y y l
  replace e := ((Vars.sees_iff z).1 e).pow (X.vars i).rich (a × Fin (P.n i))
  rw [pow_unit, pow_sup, ← mul_assoc, ← Vars.sees_iff z] at e
  have := s.nonneg
  grw [excess_inf_eq_of_le₂ l, excess_preimage₃, Vars.share_preimage _ _ (Root.off (q i)) (Root.off (k i)),
    e _ ((hasMap_mat (h.const i)).image y) (by grw [l, h.image, h.le, ShareLe.pow_inf, inf_comm]), Nat.card_prod, Nat.cast_mul, Nat.card_fin, mul_assoc,
    mul_div_left_comm, div_self_le_one, mul_one]

theorem Γ_eq (h : P.Gives R.sites ξ x) : R.Γ (mat x).ker = ulim X.𝒰 fun i => (mat (ξ i)).preimage ((D i).pow _) ⊓ (R.tuple i).space.pow b :=
  le_antisymm (excess_eq_zero₂.1 (((s.excess_sections_quotient_le h (Root.on_ker (h.on s.disjoint))).trans_eq (by simp)).antisymm (exc_nonneg ..))) (s.le_Γ h)

theorem tendsto_len (h : P.Gives R.sites ξ x) :
    Tendsto (fun i => exc ((mat (ξ i)).range ⊓ (R.tuple i).space.pow _) ((D i).pow _)) X.𝒰 (𝓝 (R.len x * R.unit)) := by
  rw [R.len_eq (h.on s.disjoint), div_mul_cancel₀ _ R.unit_pos.ne', s.Γ_eq h]; exact h.tendsto_excess₂ D

theorem len_le_add (m : ∀ p q, x p q ∈ forms P.ev P.space) (f : Matrix c a (Op X.Big)) : R.len x ≤ R.len (f * x) + V * (marking₂ x - marking₂ (f * x)) := by
  obtain ⟨g, m, o, q⟩ := exists_smul R s.disjoint P.on_space m f
  have e {a b} [Fintype a] [Fintype b] (x : Matrix a b (Op X.Big)) : marking₂ (x.map (g • ·)) = marking₂ x := matrixRank_map x (perm g)
  rw [← R.len_smul g, ← R.len_smul g (f * x), ← e, ← e (f * x), show (f * x).map (g • ·) = f.map (g • ·) * x.map (g • ·) from
    Matrix.map_mul (f := Op.mapHom _)]
  obtain ⟨ξ, h, -⟩ := exists_gives (x := x.map (g • ·)) m R.countable s.disjoint o P.on_space fun _ => le_rfl
  have o' (p r) : On R.sitesᶜ ((f.map (g • ·) * x.map (g • ·)) p r).graph := op_sum fun _ => op_mul (q ..) (o ..)
  generalize f.map (g • ·) = f, x.map (g • ·) = x at h o'
  have := R.unit_pos
  have k := s.excess_sections_quotient_le h (Root.on_ker o')
  rw [← s.Γ_eq h, excess_of_ge₂ (ker_le_mul f x), eq_sub_of_add_eq (mat x).rk_ker_add_range, eq_sub_of_add_eq (mat (f * x)).rk_ker_add_range] at k
  grw [R.len_eq o', R.len_eq (h.on s.disjoint), excess_triangle₄ _ (R.Γ (mat (f * x)).ker), k]
  exact le_of_eq (by unfold marking₂; field_simp; ring)

theorem le_len [Fintype α] {B : α → X.Seq Unit} {y : κ → ∀ i, Op (X.E i)} {r : ℕ} {f : ℕ → ℝ}
    (k : ∀ a i, (X.vars i).const (B a i) ∧ On P.sites (B a i) ∧ B a i ≤ P.space i)
    (h : ∀ a, ∀ᶠ i in X.𝒰, P.n i * rk (B a i) ≤ r ∧ Spans (X.vars i).const (P.ev i) (B a i) (y · i)) (t : Tendsto f X.𝒰 (𝓝 (C * R.unit)))
    (e : ∀ᶠ i in X.𝒰, f i ≤ P.n i * exc (univ.sup (B · i) ⊓ (R.tuple i).space) (D i)) : C ≤ R.len (row fun q => limOp X.𝒰 (y q)) := by
  choose ξ x g l using fun a => exists_range (a := Unit) (b := Fin r) (P := P) (Y := fun i => (B a i).pow _) R.countable fun i =>
    ⟨Class.pow _ (k a i).1, Class.pow _ (On.compl (k a i).2.1 s.disjoint), by grw [(k a i).2.2]⟩
  have j : P.Gives R.sites (fun i => .of fun p (q : α × Fin r) => ξ q.1 i p q.2) (.of fun p q => x q.1 p q.2) :=
    ⟨fun _ _ _ => (g _).const .., fun _ _ _ => (g _).off .., fun i => range_le_pow.2 fun _ _ => range_le_pow.1 ((g _).le i) ..,
      Matrix.ext fun p q => congr($((g q.1).eq) p q.2)⟩
  have (q : α × Fin r) : ∃ η : κ → Op X.Big, (∀ p, X.const (η p).graph) ∧ ∑ p, limOp X.𝒰 (y p) * η p = x q.1 () q.2 := by
    obtain ⟨z, m, e⟩ := mem_forms.1 ((g q.1).mem (fun i => (l _ i).1) () q.2)
    obtain ⟨η, n⟩ := skolem.1 ((h q.1).mono fun i h => h.2.exists_eq (m i))
    refine ⟨fun p => limOp X.𝒰 (η · p), fun p => graph_limOp (η · p) ▸ SubField.uprod_ultralimit (n.mono fun _ h => h.1 p), ?_⟩
    simp only [← map_mul, ← map_sum, ← e]
    exact limOp_congr (n.mono fun i h => by simpa using h.2)
  choose η m n using this
  classical
  refine le_trans (le_of_mul_le_mul_right (le_of_tendsto_of_tendsto t (s.tendsto_len j) ?_) R.unit_pos) ?_
  · filter_upwards [e, eventually_all.2 h] with i e h
    have : (univ.sup (B · i)).pow _ ≤ (mat (.of fun p (q : α × Fin r) => ξ q.1 i p q.2)).range := by
      rw [apply_sup_eq_sup_comp (Lin.Sub.pow _) (fun _ _ => pow_sup ..) (by simp)]
      exact Finset.sup_le fun a _ => ((l a i).2 (by simpa using (h a).1)).ge.trans (range_submatrix_le (.of fun p (q : α × Fin r) => ξ q.1 i p q.2) (a, ·))
    grw [← this, ← ShareLe.pow_inf, excess_pow₄, e]; simp
  exact le_of_eq_of_le (congrArg R.len (Matrix.ext fun _ q => (n q).symm)) (R.length.mul_le _ (g := .of fun p q => η q p) fun p q => m q p)

end Sees
end Pad
end SteinbergForms.Twigs.Stage
