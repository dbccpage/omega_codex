import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.HybridCopies
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.FormulaField
import Gln.GaussianModel.Ramanujan.Field.DeFinetti.InnerSymmetries

noncomputable section

namespace FormsAsCovers.Tuples.Stab
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)

def first : Set Hid := {h | h.2.1 = false}

structure Hidden (R : Type) [OpField R] where
  A : Subring R
  r : ℕ → R → ℝ
  stage (N) : IsStage A (r N)
  mv_mem (g) {x} : x ∈ A → mv g g • x ∈ A
  mul (N) {S T x y} : x ∈ A → y ∈ A → Lies (zone first S T) x → Lies (zone first S T)ᶜ y → r N (x * y) = r N x * r N y
  line (N) {S T x y} (E : MatrixUnits Bool R) : x ∈ A → y ∈ A → Lies (zone first S T) x → Lies (zone first S T)ᶜ y →
    (∀ i j, Lies (zone ∅ .univ .univ) (E.e i j) ∧ E.e i j ⫫ x ∧ E.e i j ⫫ y) →
      ∀ b, r N (E.e false false * x + E.e b (!b) * y) = (r N x + r N y - r N x * r N y) / 2

namespace Hidden
variable {R : Type} [OpField R] (Z : Hidden R) {S S' : Set Site} {F F' : Finset Site} {N : ℕ} {x : R} {f : ℕ → R}

def loc (N : ℕ) (S : Set Site) (F : Finset Site) : Subring R := Z.A ⊓ (lying R (zone {h ∈ first | h.1 ≤ N} S F) ⊓ chosen R N F)

variable {Z} in
theorem loc_mono (m : x ∈ Z.loc N S F) (s : S ⊆ S') (l : F ⊆ F') : x ∈ Z.loc N S' F' := ⟨m.1, widen m.2.1 le_rfl s l, chosen_mono m.2.2 m.2.1 l⟩

def ops (S : Set Site) : Subring (ℕ → R) where
  carrier := {f | ∃ F : Finset Site, ↑F ⊆ S ∧ ∀ N, f N ∈ Z.loc N S F}
  mul_mem' := fun ⟨F, s, a⟩ ⟨F', t, b⟩ => ⟨F ∪ F', by simp [s, t], fun N => mul_mem (loc_mono (a N) le_rfl (by simp)) (loc_mono (b N) le_rfl (by simp))⟩
  add_mem' := fun ⟨F, s, a⟩ ⟨F', t, b⟩ => ⟨F ∪ F', by simp [s, t], fun N => add_mem (loc_mono (a N) le_rfl (by simp)) (loc_mono (b N) le_rfl (by simp))⟩
  one_mem' := ⟨∅, by simp⟩
  zero_mem' := ⟨∅, by simp⟩
  neg_mem' := by simp

variable {Z}

theorem copy_mem (m : f ∈ Z.ops S) (g : Laurent.Sym) : mv g g • f ∈ Z.ops (g '' S) :=
  let ⟨F, s, m⟩ := m
  ⟨F.image g, by simpa, fun N => ⟨Z.mv_mem g (m N).1, widen (lies_mv (m N).2.1 g g) le_rfl le_rfl (Finset.coe_image ..).ge, chosen_mv (m N).2.2 g g⟩⟩

theorem ops_mono : Monotone Z.ops := fun _ _ l _ ⟨F, s, m⟩ => ⟨F, s.trans l, fun N => loc_mono (m N) l le_rfl⟩

theorem exists_countable (m : f ∈ Z.ops S) : ∃ T ⊆ S, T.Countable ∧ f ∈ Z.ops T := by
  obtain ⟨F, s, m⟩ := m
  obtain ⟨C, c, l⟩ := exists_lies f
  exact ⟨S ∩ (fun s => code (.inr none, s)) ⁻¹' C ∪ F, by simpa,
    ((c.preimage fun _ _ => by simp).mono Set.inter_subset_right).union F.countable_toSet, F, by simp,
    fun N => ⟨(m N).1, (Lies.inter (m N).2.1 (l.apply N)).mono (forall_site.2 (by simp +contextual)), (m N).2.2⟩⟩

theorem mem_ops (l : Lies (zone ∅ S F) x) (s : ↑F ⊆ S) (c : ∀ N (u : Fin (N + 1)), Commute x (miss R u F)) : (fun _ => x) ∈ Z.ops S :=
  ⟨F, s, fun N => ⟨(Z.stage N).mem (widen l), widen l, mem_chosen l (c N)⟩⟩

theorem letter_mem {x : ℕ → R} (m : ∀ v, x v ∈ Z.A) (l : ∀ v, Lies (zone {h ∈ first | h.1 = v} ∅ ∅) (x v)) (s : Site) :
    (fun N => ∑ v : Fin (N + 1), lab R v s * x v) ∈ Z.ops {s} := by
  refine ⟨{s}, by simp, fun N => sum_mem fun v _ => ⟨mul_mem ((Z.stage N).mem (widen (lies_zone_labelIdempotent v s))) (m v),
    (lying R _).mul_mem (widen (lies_zone_labelIdempotent v s)) (widen (l v) fun h m => ⟨m.1, m.2.trans_le v.is_le⟩), fun u => ?_⟩⟩
  have c (p) := (apart_zone (lies_flips (p := p) (H' := .univ) (l v) (by simp)) (lies_miss u {s})).commute
  have c' := (apart_zone (l v) (lies_miss u {s})).commute
  refine ⟨.mul_left (by simpa using (Commute.one_right _).sub_right commute_labelIdempotent) c', ?_⟩
  rw [smul_mul', flips_eq (lies_zone_labelIdempotent v s)]
  obtain rfl | n := eq_or_ne v u
  · rw [(c _).right_comm, c'.right_comm]; simp [((completeOrthogonalIdempotents_label R N s).idem v).mul_one_sub_self]
  · rw [flips_eq (l v) fun h m => by simpa [m.2, Fin.val_inj]]

variable (Z)

abbrev B := ↥(Z.ops .univ)

instance : MulSemiringAction Laurent.Sym Z.B where
  smul g f := ⟨mv g g • f.1, ops_mono (Set.subset_univ _) (copy_mem f.2 g)⟩
  one_smul f := Subtype.ext (show mv 1 1 • f.1 = f.1 by simp)
  mul_smul g h f := Subtype.ext (show mv _ _ • f.1 = mv g g • mv h h • f.1 by rw [← mv_mul, mul_smul])
  smul_zero g := Subtype.ext (smul_zero (mv g g))
  smul_add g x y := Subtype.ext (smul_add (mv g g) x.1 y.1)
  smul_one g := Subtype.ext (smul_one (mv g g))
  smul_mul g x y := Subtype.ext (smul_mul' (mv g g) x.1 y.1)

def const : R →+* Z.B := ((Pi.constRingHom ℕ R).comp con).codRestrict _ fun x =>
  mem_ops (F := ∅) (x := con x) (by simpa using lies_con (Nominal.lies x)) (by simp) (by simp)

@[simp] theorem const_apply : (Z.const x).1 N = con x := rfl

def rank (f : Z.B) : ℝ := limUnder (hyperfilter ℕ : Filter ℕ) fun N => Z.r N (f.1 N)

variable {Z}

theorem mem_A (f : Z.B) (N) : f.1 N ∈ Z.A := (f.2.choose_spec.2 N).1

theorem tendsto_rank (f : Z.B) : Tendsto (fun N => Z.r N (f.1 N)) (hyperfilter ℕ) (𝓝 (Z.rank f)) :=
  tendsto_nhds_limUnder <| ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' ((hyperfilter ℕ).map _) <| univ_mem' (f := (hyperfilter ℕ).1) fun N => by
    simpa [(Z.stage N).const (.of_fixed smul_one)] using (Z.stage N).bound (mem_A f N) Z.A.one_mem).imp fun _ => And.right

theorem exists_moved {x y : Z.B} (d : Disjoint S S') (a : x.1 ∈ Z.ops S) (b : y.1 ∈ Z.ops S') : ∃ (z : ℕ → R) (T : _),
    (∀ N, z N ∈ Z.A ∧ Lies (zone first S T) (x.1 N) ∧ Lies (zone first S T)ᶜ (z N) ∧ Lies (zone .univ S' .univ) (z N)) ∧
    Tendsto (fun N => Z.r N (z N)) (hyperfilter ℕ) (𝓝 (Z.rank y)) ∧ ∀ w,
      Tendsto (fun N => Z.r N (FreeRing.lift (Sum.elim con (cond · (x.1 N) (z N))) w)) (hyperfilter ℕ)
        (𝓝 (Z.rank (FreeRing.lift (Sum.elim Z.const (cond · x y)) w))) := by
  obtain ⟨F, s, a⟩ := a; obtain ⟨F', s', b⟩ := b
  have l (N) : Lies (zone firstᶜ S' F') (flips (· < N + 1) • y.1 N) := lies_flips (b N).2.1 (by simp +contextual [first, flipHidden_apply])
  refine ⟨fun N => flips (· < N + 1) • y.1 N, F, fun N => ⟨(Z.stage N).flips_mem _ (b N).1, widen (a N).2.1 (Set.sep_subset ..),
    zone_compl ▸ widen (l N) le_rfl d.subset_compl_left (d.mono s s').subset_compl_left, widen (l N)⟩,
    (tendsto_rank y).congr fun N => ((Z.stage N).flips_eq _ (b N).1).symm, fun w => (tendsto_rank _).congr_dist ?_⟩
  refine squeeze_zero (g := fun N : ℕ => F.card * F'.card / (N + 1 : ℝ)) (fun _ => dist_nonneg) (fun N => ?_)
    ((tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).mono_left Nat.hyperfilter_le_atTop)
  refine le_of_eq_of_le ?_ ((Z.stage N).hybrid (Finset.disjoint_coe.1 (d.mono s s')) (a N).1 (b N).1 (a N).2.1 (b N).2.1 (a N).2.2 (b N).2.2 w)
  rw [Real.dist_eq]; congr 3
  exact FreeRing.induction_on w (by simp) (by rintro (_ | _ | _) <;> simp) (by simp +contextual) (by simp +contextual)

theorem exists_inner (g : Laurent.Sym) {T : Set Site} (E : Finset Z.B) (c : T.Countable) (fix : ∀ s ∈ T, g s = s) :
    ∃ θ : Z.B, IsUnit θ ∧ θ.1 ∈ Z.ops Tᶜ ∧ ∀ b ∈ E, θ * b = g • b * θ := by
  choose F _ m using fun b : Z.B => b.2
  obtain ⟨π, fin, sub, eq⟩ := RamanujanBound.DeFinettiTheory.exists_finitary g (E.biUnion F)
  obtain ⟨θ, l, l', q⟩ := exists_swap (g := mv g π) (V := zone ∅ Tᶜ fin.toFinset)
    (fun h => Set.not_countable_univ (((h.preimage (f := fun s => code (.inr none, s)) fun _ _ => by simp).union c).mono fun s _ => by simp [em']))
    (forall_site.2 (by simpa [RamanujanBound.DeFinettiTheory.moved])) (Sum.elim (fun p : E × ℕ => p.1.1.1 p.2) fun u : Σ N, Fin (N + 1) => miss R u.2 fin.toFinset)
  have im : fin.toFinset.image π = fin.toFinset := Finset.ext (π.surjective.forall.2 (by simp [RamanujanBound.DeFinettiTheory.moved]))
  have comm (N) (u : Fin (N + 1)) : Commute θ.1 (miss R u fin.toFinset) := by simpa [mv_miss, im] using! q (.inr ⟨N, u⟩)
  have s : ↑fin.toFinset ⊆ Tᶜ := fun s m t => sub (fin.mem_toFinset.1 m) (fix s t)
  have a := mem_ops (Z := Z) l s comm
  have b := mem_ops (Z := Z) l' s fun N u => (comm N u).units_inv_left
  refine ⟨⟨_, ops_mono (Set.subset_univ _) a⟩, isUnit_iff_exists.2 ⟨⟨_, ops_mono (Set.subset_univ _) b⟩, by ext; simp, by ext; simp⟩, a,
    fun b e => Subtype.ext (funext fun N => (q (.inl (⟨b, e⟩, N))).trans (congrArg (· * θ.1) ?_))⟩
  exact mv_congr (m b N).2.1 (fun _ _ => rfl) fun s m => eq s (Finset.mem_biUnion.2 ⟨b, e, m⟩)

variable (Z) in
def register : Register R Z.B where
  ops S := (Z.ops S).comap (Subring.subtype _)
  mono _ _ l _ m := ops_mono l m
  exists_ops b := (exists_countable b.2).imp fun _ => And.right
  copy g m := copy_mem m g
  fixed := fun {_ b g} ⟨F, s, m⟩ f => Subtype.ext <| funext fun N =>
    (mv_congr (g' := 1) (π' := 1) (m N).2.1 f fun t m => f t (s m)).trans (by simp)
  const := Z.const
  const_smul _ _ := Subtype.ext (funext fun _ => mv_con.symm)
  const_comm := fun ⟨F, _, m⟩ l => Subtype.ext (funext fun N => (apart_zone (lies_con l) (m N).2.1 (b := disjoint_compl_left)).commute)
  inner g _ E c f := (exists_inner g E c f).imp fun _ h => ⟨h.1, exists_countable h.2.1, h.2.2⟩
  r := Z.rank
  r_const x := tendsto_nhds_unique (tendsto_rank _) (tendsto_const_nhds.congr fun N => by
    obtain ⟨S, c, l⟩ := exists_lies x
    obtain ⟨k, eq⟩ := Site.exists_extend c (f := fun s => code (.inr none, s)) fun _ _ _ _ => by simp
    rw [const_apply, (Z.stage N).const (widen (lies_con l)), con, RamanujanBound.copyAlong_eq l eq, rank_smul])
  r_mul {_ _ x y} d a b := by
    obtain ⟨z, T, h, t, all⟩ := exists_moved d a b
    have p := all (.of (.inr true) * .of (.inr false) - .of (.inr false) * .of (.inr true))
    have q := all (.of (.inr true) * .of (.inr false))
    have c N := (Laurent.Apart.commute ⟨_, (h N).2.1, (h N).2.2.1⟩).eq
    simp [c, fun N => (Z.stage N).const (.of_fixed smul_zero)] at p
    simp [fun N => Z.mul N (mem_A x N) (h N).1 (h N).2.1 (h N).2.2.1] at q
    exact ⟨p.symm, tendsto_nhds_unique q ((tendsto_rank x).mul t)⟩
  r_line {S S' x y} E d a b l i := by
    obtain ⟨z, T, h, t, all⟩ := exists_moved d a b
    have q := all (.of (.inl (E.e false false)) * .of (.inr true) + .of (.inl (E.e i !i)) * .of (.inr false))
    have e N := Z.line N (E.map con) (mem_A x N) (h N).1 (h N).2.1 (h N).2.2.1 (fun i j => have l := lies_con (l i j)
      ⟨widen l, apart_zone l (h N).2.1 (b := disjoint_compl_left.mono_right (by simp)),
        apart_zone l (h N).2.2.2 (b := disjoint_compl_left.mono_right (by simp))⟩) i
    simp only [MatrixUnits.map_e] at e; simp [e] at q
    exact tendsto_nhds_unique q ((((tendsto_rank x).add t).sub ((tendsto_rank x).mul t)).div_const 2)

end Hidden

end FormsAsCovers.Tuples.Stab
