import Gln.GaussianModel.RankTwo.Leaf.Heights.Sections
import Gln.GaussianModel.RankTwo.Leaf.Heights.OrbitVanishing
import Gln.GaussianModel.RankTwo.Leaf.Heights.AbstractHeights

noncomputable section
namespace RankTwoForms.Leaf.Base
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset
open Functions hiding perm
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F : Lin} [Tensor F] {ι κ : Type} [Finite ι] [Finite κ] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {A B : Pt → F.Sub ι} {V V' M M' ε η c : ℝ}
  {s : Finset Qbar} {v : ℕ}

section
variable (b : Base 𝓕)

def dim (V ε : ℝ) (s : Finset Qbar) (A : Pt → F.Sub ι) : ℝ :=
  𝒜.dim V ε s (b.image fun z => perm (Classical.epsilon fun g => b.Off fun z => perm g (A z)) (A z))

theorem le_image_of_le {X x} (h : ∀ θ, X ≤ A (θ, x)) : X ≤ b.image A x := by
  unfold image direct; exact Finset.le_inf fun _ _ => le_sup_of_le_left (by simp [arc, h])

theorem le_image (X : F.Sub ι) (x) : X ≤ b.image (fun _ => X) x := b.le_image_of_le fun _ => le_rfl
theorem image_mono (l : ∀ z, A z ≤ B z) (x) : b.image A x ≤ b.image B x := inf_mono_fun fun _ _ => sup_le_sup_right (l _) _

theorem image_inf (o : b.Off A) (o' : b.Off B) : (b.image fun z => A z ⊓ B z) = fun x => b.image A x ⊓ b.image B x := by
  unfold image direct; exact funext fun _ => .trans (inf_congr rfl fun _ _ => inf_sup_pow (o.indep ..) (o'.indep ..)) inf_inf

theorem exists_perm {B : Pt → F.Sub κ} (a : 𝓕.Fn A) (a' : 𝓕.Fn B) : ∃ g, (b.Off fun z => perm g (A z)) ∧ b.Off fun z => perm g (B z) :=
  let ⟨_, c, o⟩ := a.exists_on; let ⟨_, c', o'⟩ := a'.exists_on; let ⟨g, d⟩ := Site.exists_disjoint (c.union c') (𝒜.countable.union b.countable)
  ⟨g, fun z => On.compl (On.image (On.inl (o z)) g) d, fun z => On.compl (On.image (On.inr (o' z)) g) d⟩

theorem dim_eq (g) (a : 𝓕.Fn A) (o : b.Off fun z => perm g (A z)) : b.dim V ε s A = 𝒜.dim V ε s (b.image fun z => perm g (A z)) := by
  have o' := Classical.epsilon_spec (p := fun g => b.Off fun z => perm g (A z)) ⟨g, o⟩
  unfold dim; generalize Classical.epsilon (α := Equiv.Perm Site) _ = g' at o' ⊢
  obtain ⟨S, c, on⟩ := a.exists_on
  obtain ⟨k, f, f'⟩ := Site.exists_glue₂ (T := g' '' (S ∩ (g ⁻¹' (𝒜.sites ∪ b.sites)ᶜ ∩ g' ⁻¹' (𝒜.sites ∪ b.sites)ᶜ))) (𝒜.countable.union b.countable)
    ((c.mono Set.inter_subset_left).image _) 1 (g * g'⁻¹) (Set.disjoint_right.2 (Set.forall_mem_image.2 fun _ h => h.2.2))
    (Set.disjoint_right.2 (Set.forall_mem_image.2 (Set.forall_mem_image.2 fun _ h => by simpa using h.2.1)))
  have e z := On.congr (On.inter (on z) (On.inter (on_perm.1 (o z)) (on_perm.1 (o' z)))) (g := k * g') (h := g) fun s m => by simpa using f' _ ⟨s, m, rfl⟩
  rw [← 𝒜.dim_perm fun s m => f s (.inl m)]
  congr 1; funext x
  simp [image, direct, ← e, perm_mul, On.fixed (On.inr (b.on _)) f]

theorem dim_add (a : 𝓕.Fn A) : ∃ Z : Finset Qbar, ∀ (α : ℕ ↪ Qbar) (k m : ℕ), (∀ j, α j ∉ Z) → 0 ≤ V → 0 ≤ ε →
    b.dim (V + m * ε) ε ((range (k + m)).map α) A ≤ b.dim V ε ((range k).map α) A + m * ε * (rank A + (3 * Nat.card ι + 1) * (1 / b.d)) := by
  obtain ⟨g, o, -⟩ := b.exists_perm a a
  have pos := b.pos
  obtain ⟨Z, h⟩ := eventually_generic_iff.1 ((b.label.abs_excess_directImage_sub_mean_le b.on o.label).and (eventually_rotate (a.near (one_div_pos.2 pos))))
  refine ⟨Z, fun α k m out z p => ?_⟩
  have le j : rk (b.image (fun z => perm g (A z)) (α j)) ≤ rank A + (3 * Nat.card ι + 1) * (1 / b.d) := by
    obtain ⟨h, near⟩ := h _ (out j) 0
    replace h := neg_le_of_abs_le (h ⊤ (Class.top _))
    simp only [excess_of_ge₂ le_top, rk_top, Emb.rk_eq] at h
    grw [← card_nsmul_le_sum _ _ (Nat.card ι - rank A - 1 / b.d) fun (i : ℕ) _ => by linarith [le_of_abs_le (near (arc b.d i) rfl)]] at h
    rw [card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ pos.ne', mul_div_cancel₀ _ pos.ne'] at h
    unfold image; linarith
  simp only [b.dim_eq g a o]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_one_mul, ← add_assoc V]
    refine ((𝒜.dim_anti (by simp [cons_subset])).trans (𝒜.dim_cons o.image p (by positivity) (x := α (k + m)) (s := (range (k + m)).map α) (by simp))).trans ?_
    grw [ih, le]; linarith

end

variable (𝓕) in
abbrev Param := Base 𝓕 × ℝ × (ℕ ↪ Qbar)

variable (𝓕) in
def plain : Filter (Param 𝓕) := (fine 𝓕).curry ((𝓝[>] 0).curry (cofinite.smallSets.comap fun α => Set.range α))

theorem eventually_plain {p : Param 𝓕 → Prop} : (∀ᶠ x in plain 𝓕, p x) ↔
    ∀ᶠ b in fine 𝓕, ∀ᶠ ε in 𝓝[>] 0, ∃ Z : Finset Qbar, ∀ α : ℕ ↪ Qbar, (∀ j, α j ∉ Z) → p (b, ε, α) := by
  simp only [plain, eventually_curry_iff, (hasBasis_cofinite.smallSets.comap _).eventually_iff, Set.exists_finite_iff_finset]
  simp [Set.range_subset_iff]

variable (𝒰 : Ultrafilter (Param 𝓕))

def excess (V M : ℝ) (A : Pt → F.Sub ι) : ℝ := V * rank A - ultrafilterLimitMean 𝒰 fun p => p.1.dim V p.2.1 ((range ⌊M / p.2.1⌋₊).map p.2.2) A

theorem tendsto_dim (V M) (A : Pt → F.Sub ι) :
    Tendsto (fun p : Param 𝓕 => p.1.dim V p.2.1 ((range ⌊M / p.2.1⌋₊).map p.2.2) A) 𝒰 (𝓝 (V * rank A - excess 𝒰 V M A)) := by
  rw [excess, sub_sub_cancel]
  exact tendsto_ultrafilterLimitMean_of_le (.of_forall fun _ => (abs_of_nonneg (rk_nonneg _)).trans_le (rk_le_card _))

theorem excess_top_relations_eq_sub_dim {X : Qbar → F.Sub Unit} (o : ∀ x, On 𝒜.sitesᶜ (X x)) (p : 0 ≤ ε) : exc ⊤ (𝒜.relations v ε s X) = v - 𝒜.dim v ε s X := by
  simp [𝒜.dim_eq o p v.cast_nonneg le_rfl, 𝒜.sections_unit, excess_eq_rank_sub_rank_inf₂]

variable {𝒰}

theorem excess_submodular (n : ℕ) (a : 𝓕.Fn A) (a' : 𝓕.Fn B) :
    excess 𝒰 n M (fun z => A z ⊔ B z) + excess 𝒰 n M (fun z => A z ⊓ B z) ≤ excess 𝒰 n M A + excess 𝒰 n M B := by
  have := le_of_tendsto_of_tendsto' ((tendsto_dim 𝒰 n M A).add (tendsto_dim 𝒰 n M B))
    ((tendsto_dim 𝒰 n M fun z => A z ⊔ B z).add (tendsto_dim 𝒰 n M fun z => A z ⊓ B z)) fun ⟨b, _⟩ => by
      obtain ⟨g, o, o'⟩ := b.exists_perm a a'
      rw [b.dim_eq g a o, b.dim_eq g a' o', b.dim_eq g (a.sup a') fun z => by simpa using Class.sup _ (o z) (o' z),
        b.dim_eq g (a.inf a') fun z => by simpa using Class.inf _ (o z) (o' z)]
      simp only [Hom.map_inf, b.image_inf o o']
      refine (𝒜.dim_supermodular o.image o'.image).trans ?_
      unfold Line.dim; gcongr; apply sup_le <;> apply b.image_mono <;> simp
  linear_combination this + n * tendsto_nhds_unique (((a.sup a').tendsto.add (a.inf a').tendsto).congr fun _ => rk_sup_add_inf ..) (a.tendsto.add a'.tendsto)

theorem excess_sup_pow (n : ℕ) {Q : F.Sub Unit} {S} (a : 𝓕.Fn A) (oA : ∀ z, On S (A z)) (q : On Sᶜ Q) :
    excess 𝒰 n M (A · ⊔ Q.pow ι) = (1 - rk Q) * excess 𝒰 n M A := by
  have f := a.sup (.const (Q.pow ι))
  have := tendsto_nhds_unique (tendsto_dim 𝒰 n M (A · ⊔ Q.pow ι))
    ((((tendsto_dim 𝒰 n M A).mul_const (1 - rk Q)).const_add (n * (Nat.card ι * rk Q))).congr fun ⟨b, _⟩ => by
      obtain ⟨g, o, o'⟩ := b.exists_perm a (.const Q)
      have oA z := On.image (oA z) g
      have q := Set.image_compl_eq g.bijective ▸ On.image q g
      rw [b.dim_eq g a o, b.dim_eq g f fun z => by simpa using Class.sup _ (o z) (Class.pow _ (o' z)), ← (GaussianFoundations.perm g).rk_eq Q,
        ← 𝒜.dim_sup_pow (X := b.image _) n.cast_nonneg (fun _ => on_direct (fun z => On.inl (oA z)) (fun z => On.inr (b.on z)) _) (by sites [o' 0])]
      congr 1; funext x
      simp only [image, direct, Hom.map_sup, Lax.map_pow, sup_right_comm _ ((GaussianFoundations.perm g Q).pow ι)]
      exact (finsetInf_sup_pow (fun _ => Class.sup _ (On.inl (oA _)) (Class.pow _ (On.inr (b.on _)))) (by sites [o' 0]) _).symm)
  linear_combination -this + n * tendsto_nhds_unique (f.tendsto.congr fun z => rk_sup_pow (On.indep_compl (oA z) q)) ((a.tendsto.mul_const _).const_add _)

variable (u : 𝒰 ≤ plain 𝓕)
include u

theorem le_of_plain {f g : Param 𝓕 → ℝ} {x y} (s : Tendsto f 𝒰 (𝓝 x)) (t : Tendsto g 𝒰 (𝓝 y))
    (h : ∀ b, ∀ ε ∈ Set.Ioo 0 1, ∃ Z : Finset Qbar, ∀ α : ℕ ↪ Qbar, (∀ j, α j ∉ Z) → f (b, ε, α) ≤ g (b, ε, α)) : x ≤ y :=
  le_of_tendsto_of_tendsto s t (u (eventually_plain.2 (.of_forall fun b => eventually_of_mem (Ioo_mem_nhdsGT one_pos) (h b))))

theorem tendsto_order : Tendsto (fun p : Param 𝓕 => p.2.1) 𝒰 (𝓝 0) :=
  (((tendsto_fst.mono_left curry_le_prod).comp (tendsto_snd.mono_left curry_le_prod)).mono_left u).mono_right nhdsWithin_le_nhds

variable (a : 𝓕.Fn A)
include a

theorem excess_mono (z : 0 ≤ V) (l : V ≤ V') (m : |M| + (V' - V) ≤ M') : excess 𝒰 V M A ≤ excess 𝒰 V' M' A := by
  have t := tendsto_fine.comp ((tendsto_fst.mono_left curry_le_prod).mono_left u)
  have := le_of_plain u (tendsto_dim 𝒰 V' M' A) (((tendsto_dim 𝒰 V M A).add (((t.const_mul (3 * Nat.card ι + 1 : ℝ)).const_add (rank A)).const_mul (V' - V))).add
    ((tendsto_order u).const_mul (Nat.card ι : ℝ))) fun b ε ⟨p, _⟩ => (b.dim_add (V := V) (ε := ε) a).imp fun Z h α out => by
      have n := div_nonneg (sub_nonneg.2 l) p.le
      have lo := (le_div_iff₀ p).1 (Nat.floor_le n)
      have := a.rank_nonneg
      refine (𝒜.dim_le_of_le (Off.image (Classical.epsilon_spec ((b.exists_perm a a).imp fun _ h => h.1))) p.le (by positivity) (add_le_of_le_sub_left lo)).trans
        (add_le_add ((𝒜.dim_anti ?_).trans ((h α ⌊M / ε⌋₊ _ out z p.le).trans (by dsimp; gcongr))) ?_)
      · refine map_subset_map.2 (range_mono (Nat.le_floor ?_))
        push_cast; grw [le_abs_self M, Nat.floor_le n, Nat.floor_le (by positivity), ← add_div, m]
      · gcongr; linarith [(div_lt_iff₀ p).1 (Nat.lt_floor_add_one ((V' - V) / ε))]
  linarith

theorem excess_nonneg (z : 0 ≤ V) (l : V ≤ M) : 0 ≤ excess 𝒰 V M A :=
  le_trans (by simp [excess, dim, Line.dim, rk_bot]) (excess_mono u a (M := 0) le_rfl z (by simpa))

theorem excess_map (f : Mat ι κ) : excess 𝒰 V M (A · ⊓ ker f) + excess 𝒰 V M (fun z => (A z).map f) ≤ excess 𝒰 V M A := by
  have k := a.inf (.const (ker f))
  have := le_of_plain u (tendsto_dim 𝒰 V M A) ((tendsto_dim 𝒰 V M (A · ⊓ ker f)).add (tendsto_dim 𝒰 V M fun z => (A z).map f)) fun b ε _ => ⟨∅, fun α _ => by
    obtain ⟨g, o, -⟩ := b.exists_perm a a
    have o' : b.Off fun _ => (ker f : F.Sub ι) := fun _ => by in_class
    rw [b.dim_eq g a o, b.dim_eq g k fun z => by simpa using Class.inf _ (o z) (o' z), b.dim_eq g (a.map f) fun z => by simpa using Class.map _ (o z)]
    simp only [Hom.map_inf, Hom.map_map, Hom.map_comap, Lax.map_bot, b.image_inf o o']
    refine (𝒜.dim_exact o.image f).trans ?_
    unfold Line.dim; gcongr with x x
    · exact b.le_image _ x
    · unfold image direct
      exact Finset.le_inf fun i m => (Lin.Sub.map_mono _ (inf_le m)).trans ((Lin.Sub.map_sup ..).trans_le (sup_le_sup_left
        (by simpa only [top_inf_eq] using (map_inf_pow (X := ⊤) (Q := b.T ((0, x) + arc b.d i)) Indep.top_left f).trans_le inf_le_right) _))⟩
  linear_combination this + V * tendsto_nhds_unique ((k.tendsto.add (a.map f).tendsto).congr fun _ => rk_exact ..) a.tendsto

theorem excess_le_add (a' : 𝓕.Fn B) (z : 1 ≤ V) (m : 0 ≤ M) (h : ∀ᶠ z in generic, dist (B z) (A z) ≤ η) : excess 𝒰 V M A ≤ excess 𝒰 V M B + (V + 2 * M) * η := by
  have q := dist_nonneg.trans h.exists.choose_spec
  have := le_of_plain u (tendsto_dim 𝒰 V M B) ((tendsto_dim 𝒰 V M A).add_const (M * (η * 2))) fun b ε ⟨p, l⟩ =>
    (eventually_generic_iff.1 (eventually_rotate (h.and b.label.rk_near))).imp fun Z h α out => by
      obtain ⟨g, o, o'⟩ := b.exists_perm a a'
      have := b.pos
      rw [b.dim_eq g a o, b.dim_eq g a' o']
      refine (𝒜.dim_le_add o'.image o.image p.le (l.le.trans z)).trans (add_le_add le_rfl ((sum_le_card_nsmul _ _ (ε * (η * 2))
        (forall_mem_map.2 fun j _ => ?_)).trans ?_))
      · gcongr
        refine (excess_finsetInf_le_sum₅ ..).trans ((sum_le_card_nsmul _ _ (η * (2 * (1 / b.d))) fun i m => (excess_mono₃ (inf_le m) le_rfl).trans ?_).trans
          (by simp; field_simp; rfl))
        obtain ⟨h, r⟩ := h _ (out j) 0 (arc b.d i) rfl
        rw [excess_sup_pow₂ (o'.indep ..) (o.indep ..), Emb.excess_hom_eq]
        exact mul_le_mul ((excess_le_dist₂ ..).trans h) (by linarith [le_of_abs_le r, div_le_self (one_div_pos.2 this).le b.one_le]) (sub_nonneg.2 (rk_le_one _)) q
      · grw [card_map, card_range, nsmul_eq_mul, Nat.floor_le (by positivity), ← mul_assoc, div_mul_cancel₀ _ p.ne']
  nlinarith [neg_le_of_abs_le (a'.abs_rank_sub_le a h)]

omit a

theorem excess_le_size {A : Pt → F.Sub Unit} {n} (h : 𝓕.Size n A) : excess 𝒰 v M A ≤ n := le_of_forall_pos_le_add fun η q => by
  obtain ⟨S, c, o⟩ := h.fn.exists_on
  obtain ⟨g, d⟩ := Site.exists_disjoint c 𝒜.countable
  have few := eventually_comap.1 ((thin_of_size (v := v) (M := |M|) (𝓕.perm g h) (lt_add_of_pos_right _ (half_pos q))).directImageSectionBound_of_lt (h.fn.perm g)
    (lt_add_of_pos_right _ (half_pos q)))
  suffices v * rank A - n - η ≤ v * rank A - excess 𝒰 v M A by linarith
  refine ge_of_tendsto (tendsto_dim ..) (u (eventually_plain.2 ((tendsto_comap.eventually few).mono fun b few => ?_)))
  obtain ⟨k, f, d'⟩ := exists_copy 𝒜.countable b.countable (𝒜.countable.union (c.image g)) b.disjoint
  let b' : Base 𝓕 := ⟨b.d, _, b.label.perm k, _, b.countable.image k, (Set.disjoint_union_left.1 d').1, fun z => On.image (b.on z) k⟩
  have off : b'.Off fun z => perm g (A z) := fun z => On.compl (On.image (o z) g) (d.union_left (Set.disjoint_union_left.1 d').2.symm)
  filter_upwards [few b' rfl off, eventually_mem_nhdsWithin] with ε ⟨Z, few⟩ (p : 0 < ε)
  refine ⟨Z, fun α out => ?_⟩
  specialize few ((range ⌊M / ε⌋₊).map α) (disjoint_right.2 (forall_mem_map.2 fun j _ => out j))
    (by grw [card_map, card_range, ← le_div_iff₀ p, ← Nat.floor_le (a := |M| / ε) (by positivity), ← le_abs_self M])
  rw [excess_top_relations_eq_sub_dim off.image p.le, corank_perm, corank] at few
  rw [b.dim_eq (k⁻¹ * g) h.fn fun z => (on_image_perm (g := k)).1 (by
    rw [Set.image_compl_eq k.bijective, Set.image_union, Site.image_of_fix f, ← perm_mul, mul_inv_cancel_left]; exact off z), ← 𝒜.dim_perm f]
  refine le_trans (b := 𝒜.dim v ε ((range ⌊M / ε⌋₊).map α) (b'.image fun z => perm g (A z))) (by linarith) (le_of_eq ?_)
  congr 1; funext x; simp [image, direct, b', perm_mul]

def stage (n : ℕ) : Gauge 𝓕 where
  ht := excess 𝒰 n (2 * n)
  nonneg a := excess_nonneg u a n.cast_nonneg (by norm_cast; omega)
  const X := by
    suffices n * rk X ≤ n * rank (fun _ => X) - excess 𝒰 n (2 * n) fun _ => X by simpa
    refine ge_of_tendsto' (tendsto_dim ..) fun ⟨b, _⟩ => ?_
    obtain ⟨g, o, -⟩ := b.exists_perm (.const X) (.const X)
    rw [b.dim_eq g (.const X) o]
    exact le_trans (by simp [𝒜.rk_polys]) ((rk_tens (On.indep_compl (𝒜.on_polys _ n) (o.line 0))).ge.trans
      (rk_mono (inf_le_inf_left _ (Finset.le_inf fun x _ => le_sup_of_le_right (right_mono (b.le_image _ x))))))
  le_size := excess_le_size u
  submodular := excess_submodular n
  map f a := (le_add_of_nonneg_left (excess_nonneg u (a.inf (.const _)) n.cast_nonneg (by norm_cast; omega))).trans (excess_map u a f)
  perm k a := by
    rw [excess, excess, rank_perm]
    refine congrArg _ (congrArg _ (funext fun ⟨b, _⟩ => ?_))
    obtain ⟨g, o, -⟩ := b.exists_perm (a.perm k) a
    rw [b.dim_eq g (a.perm k) o, b.dim_eq (g * k) a] <;> simp only [perm_mul, o]
  sup_pow := excess_sup_pow n

theorem excess_twist {A : Pt → F.Sub (Fin v)} {x y : Qbar} {δ w w' : ℝ} (a : 𝓕.Fn A) (n : x ≠ 0) (h : ∀ z, 𝒜.zeros v (x * z.2 + y) δ ≤ A z) (q : 0 ≤ δ)
    (m : w ∈ Set.Icc δ v) (m' : w' ∈ Set.Icc δ v) (lo : v ≤ V) (hi : V + w + δ - w' ≤ M) :
    excess 𝒰 V M (A · ⊓ 𝒜.polys v w) ≤ excess 𝒰 (V + w + δ - w') M (A · ⊓ 𝒜.polys v w') + (w - w' + δ) * (v - rank A) := by
  have f w := a.inf (.const (𝒜.polys v w))
  have r {w} (m : w ∈ Set.Icc δ v) : rank (A · ⊓ 𝒜.polys v w) = rank A + (w - v) := ((a.tendsto.add_const _).congr fun z => by
    have := rk_sup_add_inf (A z) (𝒜.polys v w)
    rw [((𝒜.isCompl_zeros q (m.1.trans m.2)).codisjoint.mono (h z) (𝒜.polys_mono m.1)).eq_top, rk_top, Nat.card_fin, 𝒜.rk_polys (q.trans m.1) m.2] at this
    linarith).limUnder_eq
  have := le_of_plain u ((tendsto_dim 𝒰 (V + w + δ - w') M (A · ⊓ 𝒜.polys v w')).add_const (V * w)) (((tendsto_dim 𝒰 V M (A · ⊓ 𝒜.polys v w)).add
    (tendsto_dim 𝒰 (V + w + δ - w') M fun _ => 𝒜.polys v w')).add ((tendsto_order u).const_mul (v + ⌈V + v⌉₊ : ℝ))) fun b ε p => ⟨∅, fun α _ => by
      obtain ⟨S, c, o⟩ := a.exists_on
      obtain ⟨g, d⟩ := Site.exists_disjoint (c.union 𝒜.countable) (𝒜.countable.union b.countable)
      replace o : b.Off fun z => perm g (A z) := fun z => On.compl (On.image (On.inl (o z)) g) d
      have o' w : b.Off fun _ => perm g (𝒜.polys v w) := fun z => On.compl (On.image (On.inr (𝒜.on_polys ..)) g) d
      simp only [fun w V s => b.dim_eq (V := V) (ε := ε) (s := s) g (f w) fun z => by simpa using Class.inf _ (o z) (o' w z), b.dim_eq g (.const _) (o' _),
        Hom.map_inf, b.image_inf o (o' _)]
      exact 𝒜.dim_twist (c := y) (d.mono (by simp) (Set.image_mono (by simp))) n o.image (o' _).image (o' _).image
        (fun t => b.le_image_of_le fun θ => (Emb.le_iff _).2 (h (θ, t)))
        (b.le_image _) (b.le_image _) p.1.le q m m' lo (Nat.le_ceil _) (sub_add_cancel ..)⟩
  rw [r m, r m', rank_const, 𝒜.rk_polys (q.trans m'.1) m'.2] at this
  linarith [excess_nonneg u (.const (𝒜.polys v w')) (by linarith [m.1, m'.2]) hi]

variable [Complete F] [IsRich F]

theorem exists_height : ∃ H : Height 𝓕, ∀ {A : Pt → F.Sub Unit} {V} (M), 𝓕.Fn A → 0 ≤ V → excess 𝒰 V M A ≤ H.ht A := by
  let ht {ι : Type} [Finite ι] (A : Pt → F.Sub ι) := ⨆ n, (stage u n).ht A
  have t {ι : Type} [Finite ι] {A : Pt → F.Sub ι} (a : 𝓕.Fn A) : Tendsto (fun n => (stage u n).ht A) atTop (𝓝 (ht A)) :=
    tendsto_atTop_ciSup (fun m n l => excess_mono u a m.cast_nonneg (Nat.cast_le.2 l) (by rw [abs_of_nonneg (by positivity)]; linarith [Nat.cast_le (α := ℝ).2 l]))
      ⟨_, Set.forall_mem_range.2 fun n => Gauge.le_card_mul _ a.choose_spec⟩
  have big (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  have le {ι : Type} [Finite ι] {A : Pt → F.Sub ι} {V} (M) (a : 𝓕.Fn A) (z : 0 ≤ V) : excess 𝒰 V M A ≤ ht A :=
    ge_of_tendsto (t a) (((big V).and (big |M|)).mono fun n l => excess_mono u a z l.1 (by linarith))
  refine ⟨⟨⟨ht, fun a => ge_of_tendsto' (t a) fun _ => Gauge.nonneg _ a, fun X => ciSup_le fun _ => Gauge.const _ X, fun h => ciSup_le fun _ => Gauge.le_size _ h,
    fun a b => le_of_tendsto_of_tendsto' ((t (a.sup b)).add (t (a.inf b))) ((t a).add (t b)) fun _ => Gauge.submodular _ a b,
    fun f a => le_of_tendsto_of_tendsto' (t (a.map f)) (t a) fun _ => Gauge.map _ f a, fun g a => iSup_congr fun _ => Gauge.perm _ g a,
    fun a o q => tendsto_nhds_unique ((t (a.sup (.const _))).congr fun _ => Gauge.sup_pow _ a o q) ((t a).const_mul _)⟩,
    fun a h => le_of_tendsto (t a) ((big 1).mono fun n l => le_of_forall_pos_le_add fun δ p => ?_),
    fun {v _ _ _ δ _ _} a n h q m m' => le_of_tendsto (t (a.inf (.const _))) ((big v).mono fun k l => ?_)⟩, le⟩
  · obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (n + 2 * (2 * n) + 1)
    obtain ⟨B, b, near, (h : ht B ≤ _)⟩ := h η q
    exact (excess_le_add u a b l (by positivity) near).trans (by linarith [le (2 * n) b n.cast_nonneg])
  · exact (excess_twist u a n h q m m' l (by linarith [m.2, m'.1])).trans (add_le_add (le _ (a.inf (.const _)) (by linarith [m.1, m'.2])) le_rfl)

omit u

instance [LabelClaim] : Nonempty (Height 𝓕) :=
  have : (fine 𝓕).NeBot := comap_neBot_iff_frequently.2 (frequently_atTop.2 fun n => let ⟨b, l, _⟩ := exists_off 𝓕 n Set.countable_empty; ⟨_, l, b, rfl⟩)
  have : (plain 𝓕).NeBot := ⟨fun e => let ⟨Z, h⟩ := (eventually_plain.1 (eventually_false_iff_eq_bot.2 e)).exists.choose_spec.exists.choose_spec
    let ⟨α, out, _⟩ := exists_seq_eq (disjoint_empty_right Z); h α out⟩
  (exists_height (Ultrafilter.of_le (plain 𝓕))).nonempty

theorem few_of_height_le {A : Pt → F.Sub Unit} {n} (a : 𝓕.Fn A) (h : ∀ H : Height 𝓕, H.ht A ≤ n) (l : v * corank A + n < c) : DirectImageSectionBound 𝓕 A v M c := by
  have : ∀ᶠ p in plain 𝓕, v - c ≤ p.1.dim v p.2.1 ((range ⌊M / p.2.1⌋₊).map p.2.2) A := mem_iff_ultrafilter.2 fun 𝒰 u =>
    let ⟨H, le⟩ := exists_height u; (tendsto_dim 𝒰 v M A).eventually_const_le (by rw [corank] at l; linarith [h H, le M a v.cast_nonneg])
  refine (eventually_plain.1 this).mono fun b h o => (h.and eventually_mem_nhdsWithin).mono fun ε ⟨⟨Z, h⟩, (p : 0 < ε)⟩ => ⟨Z, fun s d m => ?_⟩
  obtain ⟨α, out, e⟩ := exists_seq_eq d
  rw [excess_top_relations_eq_sub_dim o.image p.le, sub_le_comm]
  refine (h α out).trans ((b.dim_eq 1 a (by simpa [perm_one])).trans_le ?_)
  simp only [perm_one]
  exact 𝒜.dim_anti (e.ge.trans (map_subset_map.2 (range_mono (Nat.le_floor ((le_div_iff₀ p).2 m)))))

end RankTwoForms.Leaf.Base
