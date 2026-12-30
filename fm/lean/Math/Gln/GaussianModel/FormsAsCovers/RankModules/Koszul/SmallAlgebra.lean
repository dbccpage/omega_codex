import Gln.GaussianModel.FormsAsCovers.RankModules.Koszul.NarrowSections
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.FlatSubspaces.Main

noncomputable section
namespace FormsAsCovers.Labels.Koszul
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tests Finset Filter
open Grand.GradedComplexes (Rees)

variable {P A : Type} [Ring A] [MulSemiringAction Laurent.Sym A] {Y : Tests.Space P} {d : ℕ} {F : Filtration Y d A} (e : ℕ × ℕ ↪ Site)

variable (A) in
def blocks : Subring A where
  carrier := {x | ∀ᶠ n in atTop, Lies (e '' {p | p.1 < n}) x}
  zero_mem' := Eventually.of_forall fun _ => .of_fixed smul_zero
  one_mem' := Eventually.of_forall fun _ => .of_fixed smul_one
  neg_mem' h := Eventually.mono h fun _ l => l.of (by simp)
  add_mem' h k := (Eventually.and h k).mono fun _ l => (lies_prod.2 l).of (by simp +contextual)
  mul_mem' h k := (Eventually.and h k).mono fun _ l => (lies_prod.2 l).of (by simp +contextual [smul_mul'])

theorem lies_blocks (x : blocks A e) : Lies (.range e) x.1 := (Eventually.exists x.2).elim fun _ l => l.mono (Set.image_subset_range ..)

variable [Nominal A]

theorem exists_room {ι κ : Type} [Finite ι] [Finite κ] (c : ι → blocks A e) (b : κ → A) :
    ∃ γ : Laurent.Sym, (∀ i, γ • (c i).1 = c i) ∧ ∀ j, γ • b j ∈ blocks A e := by
  obtain ⟨n, l⟩ := (eventually_all.2 fun i => (c i).2).exists
  obtain ⟨S, -, cS, k⟩ := (lies_pi.2 fun j => Nominal.lies (b j)).exists_countable
  obtain ⟨γ, fix, sub⟩ := Tuples.Flatten.exists_into (S := e '' {p | p.1 < n}) (S' := S \ e '' {p | p.1 < n}) (W := .range fun m => e (n, m))
    ((Set.to_countable _).image _) (cS.mono Set.sdiff_subset) (Set.infinite_range_of_injective fun _ => by simp) (by grind)
    (by simp +contextual [Set.disjoint_right, ne_of_lt])
  refine ⟨γ, fun i => (l i).fixed fix, fun j => (eventually_gt_atTop n).mono fun m lt => ((k.apply j).image γ).mono ?_⟩
  rintro _ ⟨s, h, rfl⟩
  by_cases x : s ∈ e '' {p | p.1 < n}
  · rw [fix s x]; grind
  · obtain ⟨_, q⟩ := sub ⟨s, ⟨h, x⟩, rfl⟩; exact ⟨_, lt, q⟩

variable (swaps : HasSwaps F)

def inBlocks (z : Subring.center A) : Subring.center (blocks A e) :=
  ⟨⟨z, Eventually.of_forall fun _ => .of_fixed (swaps.fix · z)⟩, Subring.mem_center_iff.2 fun y => Subtype.ext (Subring.mem_center_iff.1 z.2 y)⟩

def small : Filtration Y d (blocks A e) where
  sec D := (F.sec D).comap (blocks A e).subtype.toAddMonoidHom
  one := F.one
  mul := F.mul
  X := inBlocks e swaps F.X
  mem := F.mem
  IsChart L x := ∃ y, F.IsChart L y ∧ x = fun i => inBlocks e swaps (y i)
  params l := by
    obtain ⟨x, chart, mem, exact⟩ := F.params l
    have map := map_koszul (blocks A e).subtype.toAddMonoidHom (x := fun i => inBlocks e swaps (x i)) (y := x) fun _ _ => rfl
    refine ⟨_, ⟨x, chart, rfl⟩, mem, fun Q q c c' m m' z => ?_⟩
    obtain ⟨b, f, hb, hf, sum⟩ := exact Q q (c ·) (c' ·) m m' (funext fun T => (map c T).symm.trans congr(($z T).1))
    obtain ⟨γ, same, room⟩ := exists_room e c (Sum.elim b f)
    have fix (z : Subring.center A) (s : A) : γ • z • s = z • γ • s := (smul_mul' ..).trans (congrArg (· * _) (swaps.fix γ z))
    refine ⟨fun T => ⟨_, room (.inl T)⟩, fun T => ⟨_, room (.inr T)⟩, fun T => swaps.copy γ (hb T), fun T => swaps.copy γ (hf T),
      funext fun T => Subtype.ext (.trans ?_ (congr(γ • $sum T).trans (same T)))⟩
    exact (congrArg₂ (· + ·) ((map (fun T => ⟨_, room (.inl T)⟩) T).trans (map_koszul (DistribSMul.toAddMonoidHom A γ) (fun i => fix (x i)) b T).symm) (fix ..).symm).trans
      (smul_add ..).symm
  skoda {U V s} u v m := by
    obtain ⟨a, ha, b, hb, f, hf, sum⟩ := F.skoda u v m
    obtain ⟨γ, same, room⟩ := exists_room e (fun _ : Unit => s) ![a, b, f]
    refine ⟨⟨_, room 0⟩, swaps.copy γ ha, ⟨_, room 1⟩, swaps.copy γ hb, ⟨_, room 2⟩, swaps.copy γ hf, Subtype.ext (.trans ?_ (congr(γ • $sum).trans (same ())))⟩
    simp [Subring.smul_def, smul_mul', swaps.fix, inBlocks]

variable (H : Y.Convex)

theorem exists_hom : ∃ ψ : (small e swaps).Alg H →+* F.Alg H, ∀ (g : Y.under H), ∀ a ∈ (small e swaps).sec g, ψ ((small e swaps).of g a) = F.of g a := by
  obtain ⟨φ, h⟩ := Rees.exists_lift (F.part H) (Rees.deg ((small e swaps).part H)) (.id _) ((blocks A e).subtype.comp (Rees.val _))
    fun _ _ m => Rees.val_mem m
  have eq g a (m : a ∈ (small e swaps).part H g) : φ (Rees.of _ g a m) = Rees.of (F.part H) g a.1 m := by simp [h g _ (Rees.of_mem ..)]
  refine ⟨Ideal.quotientMap _ φ (Ideal.span_le.2 (Set.singleton_subset_iff.2 (Ideal.subset_span (eq ..)))), fun g a m => ?_⟩
  rw [Filtration.of_eq m, Filtration.of_eq (F := F) (a := a) m, ← eq g a m]; rfl

theorem exists_small (comm : ∀ {S} {a b : A}, Lies S a → Lies Sᶜ b → Commute a b) (g : Y.under H) : ∃ ψ : (small e swaps).Alg H →+* F.Alg H,
    (∀ g, ∀ x ∈ (small e swaps).deg H g, ψ x ∈ F.deg H g) ∧ (∀ x a, ∀ y ∈ freshOff F g (.range e) a, Commute (ψ x) y) ∧
      ∀ a, ∀ y ∈ scalars F g a, ∃ z : Subring.center _, z.1 ∈ (small e swaps).deg H (a • g) ∧ ψ z = y := by
  obtain ⟨ψ, h⟩ := exists_hom e swaps H
  refine ⟨ψ, fun g x m => ?_, ?_, ?_⟩
  · obtain ⟨a, k, rfl⟩ := Filtration.exists_of m
    exact h g a k ▸ Filtration.of_mem ..
  · rintro x a _ ⟨s, ⟨m, l⟩, rfl⟩
    induction x using DirectSum.Decomposition.inductionOn ((small e swaps).deg H) with
    | zero => rw [map_zero]; exact .zero_left _
    | add _ _ p q => rw [map_add]; exact p.add_left q
    | @homogeneous i x =>
      obtain ⟨b, n, q⟩ := Filtration.exists_of x.2
      rw [← q, h _ b n, commute_iff_eq, ← Filtration.of_mul (F := F) (a := b) n m rfl, ← Filtration.of_mul (b := b.1) m n (add_comm ..),
        (comm (lies_blocks e b) l).eq]
  · rintro a _ ⟨s, ⟨m, c⟩, rfl⟩
    exact ⟨(small e swaps).cen (a • g) (inBlocks e swaps ⟨s, c⟩), Filtration.of_mem .., h _ _ m⟩

end FormsAsCovers.Labels.Koszul
