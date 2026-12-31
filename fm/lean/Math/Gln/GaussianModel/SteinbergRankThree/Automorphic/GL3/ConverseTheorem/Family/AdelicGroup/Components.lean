import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Matrix

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {a b g u κ : G k n} {S S' : Set (Option (Place k))} {v : Place k} {ψ : AddChar (Adele k) Circle}

theorem _root_.AutomorphicGLn.Statement.Adelic.Agree.rfl {w} : Agree g g w := by cases w <;> exact fun _ _ => Eq.refl _
theorem agree_none_iff : Agree a b none ↔ infPart a = infPart b := (Matrix.GeneralLinearGroup.ext_iff (infPart a) (infPart b)).symm

def locPart (v : Place k) : G k n →* GL (Fin n) (v.adicCompletion k) := Matrix.GeneralLinearGroup.map (compAt v)

@[simp] theorem infPart_apply (g : G k n) (i j) : infPart g i j = (g i j).1 := rfl
@[simp] theorem locPart_apply (v) (g : G k n) (i j) : locPart v g i j = (g i j).2 v := rfl
theorem agree_some_iff : Agree a b (some v) ↔ locPart v a = locPart v b :=
  (Matrix.GeneralLinearGroup.ext_iff (locPart v a) (locPart v b)).symm

theorem _root_.AutomorphicGLn.Statement.Adelic.Agree.symm {w} (h : Agree a b w) : Agree b a w := by
  cases w <;> exact fun i j => (h i j).symm

theorem _root_.AutomorphicGLn.Statement.Adelic.Agree.trans {w} (h : Agree a b w) (h' : Agree b g w) : Agree a g w := by
  cases w <;> exact fun i j => (h i j).trans (h' i j)

theorem _root_.AutomorphicGLn.Statement.Adelic.Agree.mul {w} (h : Agree a b w) (h' : Agree g u w) : Agree (a * g) (b * u) w := by
  cases w <;> simp only [agree_none_iff, agree_some_iff, map_mul] at * <;> rw [h, h']

theorem _root_.AutomorphicGLn.Statement.Adelic.Agree.inv {w} (h : Agree a b w) : Agree a⁻¹ b⁻¹ w := by
  cases w <;> simp only [agree_none_iff, agree_some_iff, map_inv] at * <;> rw [h]

theorem ext_agree (h : ∀ w, Agree a b w) : a = b :=
  Units.ext (Matrix.ext fun i j => adele_ext (h none i j) fun v => h (some v) i j)

theorem Grp.ext (h : infPart a = infPart b) (h' : ∀ v, locPart v a = locPart v b) : a = b :=
  ext_agree fun w => w.rec (agree_none_iff.2 h) fun v => agree_some_iff.2 (h' v)

theorem Grp.idem_mul (S : Set (Option (Place k))) : idem S * idem S = idem S := by
  classical
  refine adele_ext ?_ fun v => ?_ <;> simp +contextual

def part (S : Set (Option (Place k))) : G k n →* G k n := Units.map
  { toFun a := 1 + idem S • (a - 1)
    map_one' := by simp
    map_mul' a b := by
      rw [show a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) by noncomm_ring]
      simp only [mul_add, add_mul, one_mul, mul_one, smul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Grp.idem_mul]
      abel }

theorem coe_part (S) (g : G k n) : (part S g).1 = 1 + idem S • (g.1 - 1) := rfl

theorem Grp.part_apply (S) (g : G k n) (i j) : part S g i j = (1 : G k n) i j + idem S * (g i j - (1 : G k n) i j) := rfl

theorem agree_part {w} (h : w ∈ S) (g : G k n) : Agree (part S g) g w := by
  classical
  cases w <;> intro i j <;> simp [Grp.part_apply, h]

theorem agree_part_one {w} (h : w ∉ S) (g : G k n) : Agree (part S g) 1 w := by
  classical
  cases w <;> intro i j <;> simp [Grp.part_apply, h]

theorem Grp.infPart_part [Decidable (none ∈ S)] : infPart (part S g) = if none ∈ S then infPart g else 1 := by
  split_ifs with h
  · exact agree_none_iff.1 (agree_part h g)
  · exact (agree_none_iff.1 (agree_part_one h g)).trans (map_one _)

theorem Grp.locPart_part [Decidable (some v ∈ S)] : locPart v (part S g) = if some v ∈ S then locPart v g else 1 := by
  split_ifs with h
  · exact agree_some_iff.1 (agree_part h g)
  · exact (agree_some_iff.1 (agree_part_one h g)).trans (map_one _)

variable (k n) in
def SubgroupAtPlaces (S : Set (Option (Place k))) : Subgroup (G k n) where
  carrier := atPlaces n S
  one_mem' _ _ := .rfl
  mul_mem' ha hb w h := by simpa using (ha w h).mul (hb w h)
  inv_mem' ha w h := by simpa using (ha w h).inv

theorem At_mono (h : S ⊆ S') : SubgroupAtPlaces k n S ≤ SubgroupAtPlaces k n S' := fun _ hg w hw => hg w fun l => hw (h l)
theorem part_mem_At (S) (g : G k n) : part S g ∈ SubgroupAtPlaces k n S := fun _ h => agree_part_one h g

theorem Grp.part_eq (h : ∀ w ∈ S, Agree g a w) (ha : a ∈ SubgroupAtPlaces k n S) : part S g = a := ext_agree fun w => by
  by_cases hw : w ∈ S
  · exact (agree_part hw g).trans (h w hw)
  · exact (agree_part_one hw g).trans (ha w hw).symm

theorem mem_At_iff_part : g ∈ SubgroupAtPlaces k n S ↔ part S g = g := ⟨Grp.part_eq fun _ _ => .rfl, fun h => h ▸ part_mem_At S g⟩

theorem part_part (S S') (g : G k n) : part S (part S' g) = part (S ∩ S') g := by
  classical
  refine Grp.ext ?_ fun v => ?_ <;> simp only [Grp.infPart_part, Grp.locPart_part, Set.mem_inter_iff, ite_and]

@[simp] theorem part_univ (g : G k n) : part .univ g = g := mem_At_iff_part.1 fun _ h => (h trivial).elim
@[simp] theorem part_empty (g : G k n) : part ∅ g = 1 := Grp.part_eq (fun _ h => h.elim) (one_mem _)

theorem part_union (h : Disjoint S S') (g : G k n) : part (S ∪ S') g = part S g * part S' g := by
  classical
  have := Set.disjoint_left.1 h
  refine Grp.ext ?_ fun v => ?_ <;> simp only [map_mul, Grp.infPart_part, Grp.locPart_part, Set.mem_union] <;>
    split_ifs <;> first | tauto | simp

theorem part_mul_part_compl (S) (g : G k n) : part S g * part Sᶜ g = g := by
  rw [← part_union disjoint_compl_right, Set.union_compl_self, part_univ]

theorem commute_of_At (h : Disjoint S S') (ha : a ∈ SubgroupAtPlaces k n S) (hb : b ∈ SubgroupAtPlaces k n S') : Commute a b := ext_agree fun w => by
  have key {a : G k n} (b : G k n) (h : Agree a 1 w) : Agree (a * b) (b * a) w :=
    (h.mul .rfl).trans (by simpa using (Agree.rfl (g := b)).mul h.symm)
  by_cases hw : w ∈ S
  · exact (key a (hb w (h.notMem_of_mem_left hw))).symm
  · exact key b (ha w hw)

theorem atInfinity_apply (a : GL (Fin n) ℂ) (i j) : (atInfinity a : G k n) i j = (a i j, (1 : Matrix _ _ _) i j) := rfl
@[simp] theorem infPart_atInfinity (a : GL (Fin n) ℂ) : infPart (atInfinity a : G k n) = a := rfl

@[simp] theorem locPart_atInfinity (v) (a : GL (Fin n) ℂ) : locPart v (atInfinity a : G k n) = 1 :=
  Units.ext (Matrix.ext fun i j => by by_cases h : i = j <;> simp [atInfinity_apply, h])

theorem atInfinity_mem_At (a : GL (Fin n) ℂ) : atInfinity a ∈ SubgroupAtPlaces k n {none} := by
  rintro (_ | v) h
  · exact (h rfl).elim
  · simp [agree_some_iff]

theorem part_none (g : G k n) : part {none} g = atInfinity (infPart g) :=
  Grp.part_eq (by simp [agree_none_iff]) (atInfinity_mem_At _)

theorem mem_At_finite_iff : g ∈ SubgroupAtPlaces k n {none}ᶜ ↔ infPart g = 1 := by
  change (∀ w ∉ _, _) ↔ _
  simp [agree_none_iff]

theorem commute_atInfinity (a : GL (Fin n) ℂ) (h : infPart g = 1) : Commute (atInfinity a) g :=
  commute_of_At disjoint_compl_right (atInfinity_mem_At a) (mem_At_finite_iff.2 h)

theorem exists_locPart_eq (v : Place k) (a : GL (Fin n) (v.adicCompletion k)) : ∃ g ∈ SubgroupAtPlaces k n {some v}, locPart v g = a := by
  let f (b : Matrix (Fin n) (Fin n) (v.adicCompletion k)) : Matrix (Fin n) (Fin n) (Adele k) := 1 + (b - 1).map (singleAt v)
  have h0 (b) : (RingHom.fst _ _).mapMatrix (f b) = 1 := by
    rw [map_add, map_one, add_eq_left]; ext i j; simp
  have h1 (b) : (compAt v).mapMatrix (f b) = b := by
    rw [map_add, map_one, ← eq_sub_iff_add_eq']; exact Matrix.ext fun i j => singleAt_self v _
  have h2 (b w) (h : w ≠ v) : (compAt w).mapMatrix (f b) = 1 := by
    rw [map_add, map_one, add_eq_left]; exact Matrix.ext fun i j => singleAt_of_ne h _
  have inv (b c) (h : b * c = 1) : f b * f c = 1 := by
    have e0 : (RingHom.fst _ _).mapMatrix (f b * f c) = (RingHom.fst _ (FiniteAdeleRing (𝓞 k) k)).mapMatrix 1 := by
      rw [map_mul, h0, h0, map_one, one_mul]
    have e1 (w) : (compAt w).mapMatrix (f b * f c) = (compAt w).mapMatrix 1 := by
      obtain rfl | hw := eq_or_ne w v
      · rw [map_mul, h1, h1, h, map_one]
      · rw [map_mul, h2 _ _ hw, h2 _ _ hw, map_one, one_mul]
    exact Matrix.ext fun i j => adele_ext (congrFun₂ e0 i j) fun w => congrFun₂ (e1 w) i j
  refine ⟨⟨f a.1, f a⁻¹.1, inv _ _ a.mul_inv, inv _ _ a.inv_mul⟩, ?_, Units.ext (h1 _)⟩
  rintro (_ | w) h
  · rw [agree_none_iff, map_one]; exact Units.ext (h0 _)
  · rw [agree_some_iff, map_one]; exact Units.ext (h2 _ _ (by simpa using h))

end AutomorphicGLn.Family
