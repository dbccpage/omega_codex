import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.Basic
import Gln.GaussianModel.Foundations.ChargedBits.Covariances
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts
import Gln.GaussianModel.MaassForms.RichFields.Hall.BidiagonalBlock

noncomputable section
namespace SteinbergForms.Crossing.Fibres
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Set Equiv
variable {k : Lin} [Tensor k] {ι : Type} [Finite ι] {S U : Set Site}

theorem exists_clear {R : Set Site} (s : S.Countable) (u : U.Countable) (r : R.Countable) (d : Disjoint U S) :
    ∃ g : Perm Site, (∀ x ∈ U, g x = x) ∧ Disjoint (g '' R) S := by
  obtain ⟨σ, a, b⟩ := Hall.exists_exchange s (u.union r)
  have fix {x} (m : x ∈ U ∪ R) (n : x ∉ S) : σ⁻¹ x = x := σ.symm_apply_eq.2 (b x (not_or.2 ⟨n, a.notMem_of_mem_left (.inr m)⟩)).symm
  refine ⟨σ⁻¹, fun x m => fix (.inl m) (d.notMem_of_mem_left m), disjoint_left.2 ?_⟩
  rintro _ ⟨x, m, rfl⟩ h
  exact a.notMem_of_mem_left (.inl h) (by simpa using by_contra fun n => n (fix (.inr m) n ▸ h))

variable (k) in
def Blocks : Lin := k

namespace Blocks

def split : Site ≃ Site × ℕ := (Cardinal.eq.1 (by simp : Cardinal.mk Site = _)).some

def owner (s : Site) : Site := (split s).1

def plain : Site ↪ Site := ⟨fun s => split.symm (s, 0), fun _ => by simp⟩

def block : Perm Site →* Perm Site := .mk' (fun g => split.symm.permCongr (g.prodCongr 1)) fun _ _ => by ext; simp; rfl

@[simp] theorem blockIndex_plain (s) : owner (plain s) = s := congrArg Prod.fst (split.apply_symm_apply _)
@[simp] theorem blockIndex_block (g s) : owner (block g s) = g (owner s) := by simp [owner, block]
@[simp] theorem block_plain (g s) : block g (plain s) = plain (g s) := congrArg (split.symm <| Prod.map g id ·) (split.apply_symm_apply _)

theorem block_eq {g : Perm Site} {s} (h : g (owner s) = owner s) : block g s = s := split.symm_apply_eq.2 (Prod.ext h rfl)

theorem countable (h : S.Countable) : (owner ⁻¹' S).Countable := ((h.prod countable_univ).preimage split.injective).mono fun _ m => by exact ⟨m, trivial⟩

instance : Sited (Blocks k) where
  toRanked := inferInstanceAs (Ranked k)
  perm g := perm (L := k) (block g)
  perm_one X := (congrArg (perm (L := k) · X) (map_one block)).trans (perm_one (L := k) X)
  perm_mul g h X := (congrArg (perm (L := k) · X) (map_mul block g h)).trans (perm_mul (L := k) _ _ X)
  exists_fixed X := let ⟨_, c, o⟩ := Sited.exists_fixed (L := k) X; ⟨_, c.image owner, fun _ h => o _ fun s m => block_eq (h _ ⟨s, m, rfl⟩)⟩

instance [Complete k] : Complete (Blocks k) := inferInstanceAs (Complete k)

def of : Emb k (Blocks k) := Emb.id k

def out : Emb (Blocks k) k := Emb.id k

theorem of_surjective : Function.Surjective fun X : k.Sub ι => of X := fun X => ⟨X, rfl⟩

theorem perm_of (g) (X : k.Sub ι) : perm g (of X) = of (perm (block g) X) := rfl

theorem on_of {X : k.Sub ι} : On S (of X) ↔ On (owner ⁻¹' S) X := by
  refine ⟨fun ⟨T, sub, c, h⟩ => ?_, fun ⟨T, sub, c, h⟩ =>
    ⟨_, image_subset_iff.2 sub, c.image _, fun g e => congrArg (of (k := k) ·) (h _ fun s m => block_eq (e _ ⟨s, m, rfl⟩))⟩⟩
  obtain ⟨V, v, o⟩ := exists_on X
  obtain ⟨g, fix, d⟩ := exists_clear ((v.image owner).mono sdiff_subset) c (v.image owner) disjoint_sdiff_right
  refine On.mono (On.inter o (show On (block g '' V) X by rw [← of.eq_iff.1 ((perm_of g X).symm.trans (h g fix))]; exact On.image o _)) ?_
  rintro _ ⟨m, s, n, rfl⟩
  exact sub (by_contra fun t => d.notMem_of_mem_left ⟨_, ⟨s, n, rfl⟩, (blockIndex_block ..).symm⟩ ⟨⟨_, m, rfl⟩, t⟩)

instance : Tensor (Blocks k) := ⟨fun a b => Tensor.rk_tens (L := k) (on_of.1 a) (on_of.1 b)⟩

def emb : SitedFieldEmbedding k (Blocks k) := ⟨of.comp (TestsBoundedBy.move plain), fun g X => congrArg (of (k := k) ·) (TestsBoundedBy.perm_move (on_univ X) fun s _ => block_plain g s).symm⟩

theorem absolute [Complete k] [IsRich k] : Absolute (emb (k := k)) := Absolute.Joins.of_local fun S c => by
  classical
  obtain ⟨u, -, d⟩ := exists_clear c countable_empty (countable c) (by simp)
  have new {s} (m : owner s ∈ S) : u s ∉ S := d.notMem_of_mem_left ⟨s, m, rfl⟩
  obtain ⟨g, h⟩ := Site.exists_extend (countable c) (f := fun s => if plain (owner s) = s then owner s else u s) fun a m b n e => by
    have := new m; have := new n; have := u.injective.eq_iff (a := a) (b := b)
    simp only [mem_preimage] at m n; grind
  obtain ⟨φ, im⟩ := Absolute.exists_imitates (j := emb (k := k)) (graph := Op.graph) (S := S) (d := udiag (hyperfilter ℕ) k) (M := Blocks k) (P := ⊤)
    ((((udiag (hyperfilter ℕ) k).toEmb.comp (perm g)).comp out).toPartialRankEmbedding ⊤) (.id _) (fun _ => trivial) (fun _ => rfl) (fun {a X} o e => by
      rw [e, SitedFieldEmbedding.on_iff] at o
      refine congrArg (udiag _ k ·) ((congrArg (perm (L := k) g ·) (e.trans (TestsBoundedBy.move_eq (g := g⁻¹) o fun s m => ?_))).trans (perm_perm_inv ..))
      exact g.symm_apply_eq.2 (by simp [h (plain s) (by simpa)]))
    fun {a T} o l t => SitedFieldEmbedding.on (udiag _ k) (On.mono (On.image (On.inter (on_of.1 o) (on_of.1 t)) g) (by
      rintro _ ⟨s, ⟨m, n⟩, rfl⟩
      rw [h s m]; split_ifs; exacts [n, mt (@l _) (new m)]))
  exact ⟨_, _, _, φ, .upow k _, im⟩

theorem merges [Complete k] [IsRich k] (h : ∀ (g : Perm Site) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) → ∀ {ι : Type} [Finite ι] (X : k.Sub ι),
    ∃ Θ, On Rᶜ Θ ∧ IsPacking Θ ∧ turn Θ X = perm g X) : Merges (⊤ : SubField (Blocks k)) where
  packings ι _ _ := let ⟨_, p, _⟩ := (IsRich.out (k := k)).packings ι; ⟨_, p.hom of.toHom, trivial⟩
  swaps g R r fix _ _ X _ ε p := by
    obtain ⟨X, rfl⟩ := of_surjective X
    obtain ⟨Θ, o, q, e⟩ := h (block g) _ (countable r) (fun _ m => block_eq (fix _ m)) X
    exact ⟨of Θ, trivial, on_of.2 o, q.hom of.toHom, by rwa [perm_of, ← e, map_turn, dist_self]⟩
  merge {_ _ X R} _ r := by
    obtain ⟨X, rfl⟩ := of_surjective X
    obtain ⟨V, v, on⟩ := exists_on X
    obtain ⟨t, n⟩ := r.exists_notMem
    obtain ⟨g, fix, sub⟩ := exists_perm_into (V := owner ⁻¹' {t}) (countable r.countable) v
      (infinite_of_injective_forall_mem (f := fun n : ℕ => split.symm (t, n)) (fun _ => by simp) (by simp [owner])) (.preimage _ (by simpa))
    obtain ⟨Θ, o, q, e⟩ := h g _ (countable r.countable) fix X
    exact ⟨of Θ, trivial, on_of.2 o, q.hom of.toHom, R ∪ {t}, r.union (by simp), by rw [← map_turn, e]; exact on_of.2 (On.mono (On.image on g) sub)⟩

end Blocks

variable (k) in
theorem exists_merges [Complete k] [IsRich k] : ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (j : SitedFieldEmbedding k K), Absolute j ∧ Merges (⊤ : SubField K) := by
  refine ⟨Blocks (FieldUltrapower (hyperfilter ℕ) k), inferInstance, inferInstance, _, Absolute.Joins.trans Blocks.absolute (.upow k (hyperfilter ℕ)), Blocks.merges fun g R r fix ι _ X => ?_⟩
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  choose Θ _ o p d using fun n : ℕ => (IsRich.out (k := k)).swaps g R r fix (X := X n) trivial _ (Nat.one_div_pos_of_nat (n := n))
  choose Q e using fun n => (p n).source
  refine ⟨ulim _ Θ, on_ultralimit (.of_forall o), ⟨⟨ulim _ Q, by simpa using congrArg (ulim (hyperfilter ℕ)) (funext e)⟩,
    by simpa using congrArg (ulim (hyperfilter ℕ)) (funext (p · |>.target)), by simpa using congrArg (ulim (hyperfilter ℕ)) (funext (p · |>.functional)),
    by simpa using congrArg (ulim (hyperfilter ℕ)) (funext (p · |>.injective))⟩, ?_⟩
  obtain ⟨_, e⟩ := ultralimit_natural₂ (K := fun _ => k) (hyperfilter ℕ) Θ X (fun {L : Lin} (a : L.Sub (Unit ⊕ Unit)) (b : L.Sub ι) => Galois.turn a b) (by simp)
  rw [← e, ← ultralimit_perm]
  exact ultralimit_eq_iff.2 ((squeeze_zero (fun _ => dist_nonneg) (d · |>.le) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left Nat.hyperfilter_le_atTop)

end SteinbergForms.Crossing.Fibres
