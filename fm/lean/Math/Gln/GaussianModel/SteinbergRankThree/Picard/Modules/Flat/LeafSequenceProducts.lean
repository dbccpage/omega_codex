import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LeafSequences
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.BranchesRoots

namespace SteinbergRankThree.Hodge

open GaussianFoundations GaussianFoundations.Galois Maass Finset

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {I : Type}

namespace Copy

instance : CommMonoid (Copy V) where
  mul := .mul
  one := ⟨⊤, ⊥, fun _ => ∅, by simp, fun _ => Class.top _, fun _ => Class.bot _, fun _ => Class.top _, fun _ => Class.bot _⟩
  mul_assoc _ _ _ := Copy.ext (inf_assoc ..) (sup_assoc ..) (sup_assoc ..)
  mul_comm _ _ := Copy.ext (inf_comm ..) (sup_comm ..) (sup_comm ..)
  one_mul _ := Copy.ext (top_inf_eq _) (bot_sup_eq _) (bot_sup_eq _)
  mul_one _ := Copy.ext (inf_top_eq _) (sup_bot_eq _) (sup_bot_eq _)

variable (s : Finset I) (F : I → Copy V) (n : ℕ) {f g : Copy V} {Q R : ℕ → Set Site}

theorem mul_def (f g : Copy V) : f * g = f.mul g := rfl

theorem prod_source : (∏ i ∈ s, F i).source n = s.inf fun i => (F i).source n := by
  induction s using cons_induction; exacts [rfl, by simp only [prod_cons, inf_cons, mul_def, mul_source, *]]

theorem prod_kernel : (∏ i ∈ s, F i).kernel n = s.sup fun i => (F i).kernel n := by
  induction s using cons_induction; exacts [rfl, by simp only [prod_cons, sup_cons, mul_def, mul_kernel, *]]

theorem prod_sites : (∏ i ∈ s, F i).sites n = s.sup fun i => (F i).sites n := by
  induction s using cons_induction; exacts [rfl, by simp only [prod_cons, sup_cons, mul_def, mul_sites, Set.sup_eq_union, *]]

theorem Off.mono (o : f.Off Q) (l : ∀ n, R n ⊆ Q n) : f.Off R := ⟨o.pos, fun n => (o.disjoint n).mono_left (l n)⟩

theorem Off.sys_mul (o : g.Off f.sites) : (f.mul g).sys = f.sys * g.sys :=
  funext fun n => (sys_mul_of_disjoint (o.disjoint n) (f.on_source n) (f.on_kernel n) (g.on_source n) (g.on_kernel n)).symm

theorem Off.rank_mul (o : g.Off f.sites) : (f.mul g).rank = f.rank * g.rank := funext fun n => by
  simpa only [Pi.mul_apply, Sys.rank_mul, Sys.rank_sys] using congr(($o.sys_mul n).rank)

theorem Off.mul (a : f.Off Q) (b : g.Off Q) (o : g.Off f.sites) : (f.mul g).Off Q :=
  ⟨fun n => o.rank_mul ▸ mul_pos (a.pos n) (b.pos n), fun n => (a.disjoint n).union_right (b.disjoint n)⟩

end Copy

theorem Sheaf.mul_mul (X : Sheaf V) (f g : Copy V) : (X.mul f).mul g = X.mul (f.mul g) :=
  Sheaf.ext (inf_assoc ..) (sup_assoc ..) (sup_assoc ..) (inf_assoc ..) rfl

end SteinbergRankThree.Hodge

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {𝓛 : LeafFamily v} {Q : ℕ → Set Site} {J : ℕ} {φ : ℕ → Profile G}

@[simps] def padCopy {R : ℕ → Frame Ω G P} (m : ∀ n, R n ∈ v.frames) (γ : ℕ → Profile G) : Copy v.variety :=
  ⟨fun n => (R n).space, fun n => (R n).K v.pt (γ n), fun n => (R n).sites, fun n => (R n).countable, fun n => v.const_space (m n),
    fun n => v.field_K (m n) _, fun n => (R n).on_space, fun n => (R n).on_K ..⟩

namespace LeafSequence

variable (B : LeafSequence 𝓕 𝓛) (k : ℕ)

variable (φ) in
@[simps!] def copy : Copy v.variety :=
  { padCopy (fun n => (B.leaf n).mem k) φ with
    sites := B.sites
    countable n := (B.leaf n).countable
    on_source n := On.mono (B.frame k n).on_space ((B.leaf n).sites_le k)
    on_kernel n := On.mono ((B.frame k n).on_K ..) ((B.leaf n).sites_le k) }

variable (t : IsThin S φ)
include t

theorem fits (n) : S.Fits (B.frame k n) (φ n) :=
  ⟨v.subset ((B.leaf n).mem k), t.small n, ((t.wide n).trans (B.wide n)).trans ((B.leaf n).width_le k)⟩

theorem rank_copy : (B.copy φ k).rank = fun n => (B.frame 0 n).unit * (φ n).area := funext fun n => by
  simpa [Surface.Var.pad, (B.leaf n).unit_eq k, Copy.rank] using v.rank_pad (B.fits k t n)

theorem off (d : ∀ n, Disjoint (B.sites n) (Q n)) : (B.copy φ k).Off Q :=
  ⟨fun n => B.rank_copy k t ▸ mul_pos (Frame.unit_pos _) (t.area_pos n), fun n => (d n).symm⟩

theorem mild : 𝓕.Mild (B.copy φ k).sys := .of_width ((B.hasWidth k).width t (lt_add_one _))

end LeafSequence

variable (φ) in
def leafSequenceProduct (B : Fin J → LeafSequence 𝓕 𝓛) (k : Fin J → ℕ) : Copy v.variety := ∏ j, (B j).copy φ (k j)

variable {B : Fin J → LeafSequence 𝓕 𝓛} (k : Fin J → ℕ)

theorem leafProduct_cons (C : LeafSequence 𝓕 𝓛) (a) : leafSequenceProduct φ (Fin.cons C B) (Fin.cons a k) = (C.copy φ a).mul (leafSequenceProduct φ B k) := Fin.prod_univ_succ _

theorem leafProduct_source (n) : (leafSequenceProduct φ B k).source n = Stars.spaces fun j => (B j).frame (k j) n := Copy.prod_source ..

theorem leafProduct_kernel (n) : (leafSequenceProduct φ B k).kernel n = Stars.kernels (fun j => (B j).frame (k j) n) (fun _ => φ n) v.pt := Copy.prod_kernel ..

theorem leafProduct_sites (n) : (leafSequenceProduct φ B k).sites n = ⋃ j, (B j).sites n := by simp [leafSequenceProduct, Copy.prod_sites]

namespace Fresh

variable (f : Fresh B Q)
include f

theorem frames (n) : Pairwise fun i j => Disjoint ((B i).frame (k i) n).sites ((B j).frame (k j) n).sites :=
  (f.pairwise n).mono fun _ _ => .mono (Leaf.sites_le ..) (Leaf.sites_le ..)

theorem sys_leafProduct : (leafSequenceProduct φ B k).sys = ∏ j, ((B j).copy φ (k j)).sys := funext fun n => by
  rw [Copy.sys, leafProduct_source, leafProduct_kernel, ← Stars.prod_sys (f.frames k n), Finset.prod_apply]; rfl

variable (t : IsThin S φ)
include t

theorem rank_leafProduct : (leafSequenceProduct φ B k).rank = fun n => Stars.jets (fun j => (B j).frame 0 n) fun _ => φ n := funext fun n => by
  rw [Copy.rank, leafProduct_source, leafProduct_kernel, Stars.excess_kernels_eq_prod₂ (f.frames k n)]
  exact prod_congr rfl fun j _ => congrFun ((B j).rank_copy _ t) n

theorem leafSequenceProduct_off : (leafSequenceProduct φ B k).Off Q := ⟨fun n => f.rank_leafProduct k t ▸ Stars.jets_pos _ fun _ => t.ne_zero n, fun n => by
  simpa [leafProduct_sites] using fun j => (f.off n j).symm⟩

theorem mild : 𝓕.Mild (leafSequenceProduct φ B k).sys := f.sys_leafProduct k ▸ .prod fun j _ => (B j).mild _ t

end Fresh

end

end SteinbergRankThree.Picard.Modules
