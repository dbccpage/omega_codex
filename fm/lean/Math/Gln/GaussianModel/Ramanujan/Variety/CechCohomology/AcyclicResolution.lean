import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.GoodDegrees
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Stalks

noncomputable section
namespace RamanujanBound.Variety.Mod
open CategoryTheory Function
variable {k : Type} [CommRing k] {X : Variety k} {M : X.Mod} {L : ℕ → X.Mod} {g : X.G}

theorem Good.exists_ker {N : X.Mod} (hM : M.Good g) (hN : N.Good g) (f : M ⟶ N) {c : X.H 0 (ker f)} (hc : c ∈ ((ker f).H 0).deg g) :
    ∃ z ∈ (ker f).deg g, X.toH (ker f) z = c := by
  obtain ⟨x, hx, e⟩ := hM.exists ((mapH (M.incl _) 0).map_mem hc)
  have z : f x = 0 := hN.eq_zero (f.map_mem hx) (toH_eq_zero.1 (by rw [← mapH_toH, e]; simp [mapH_mapH, f.hom.comp_ker_subtype]))
  exact ⟨⟨x, z⟩, hx, (ShortExact.sub f.hom.ker).injective (by rwa [mapH_toH])⟩

structure Resolves (ε : M ⟶ L 0) (d : ∀ i, L i ⟶ L (i + 1)) : Prop where
  d_ε (m : M) : d 0 (ε m) = 0
  d_d (i : ℕ) (x : L i) : d (i + 1) (d i x) = 0
  inj : X.InjOn .univ ε.hom
  exact_zero : X.ExactOn .univ ε.hom (d 0).hom
  exact (i : ℕ) : X.ExactOn .univ (d i).hom (d (i + 1)).hom

namespace Resolves
variable {ε : M ⟶ L 0} {d : ∀ i, L i ⟶ L (i + 1)} (R : Resolves ε d)

theorem short (i : ℕ) : X.ShortExact ((L i).incl (d i).hom.ker).hom (lift (d i) (d (i + 1)).hom.ker (R.d_d i)).hom :=
  .of_on (.of_injective Subtype.val_injective) (.of_exact fun x => ⟨fun h => ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩, fun ⟨y, e⟩ => e ▸ Subtype.ext y.2⟩)
    ((exactOn_iff_surjOn (R.d_d i)).1 (R.exact i))

theorem isoOn : X.IsoOn .univ (lift ε (d 0).hom.ker R.d_ε).hom :=
  .mk (.of_comp (f := ε.hom.codRestrict (d 0).hom.ker R.d_ε) (g := (d 0).hom.ker.subtype) (by convert R.inj; rfl))
    ((exactOn_iff_surjOn R.d_ε).1 R.exact_zero)

def start (j : ℕ) : M.H j ≅ (ker (d 0)).H j := isoOfBijective (mapH (lift ε (d 0).hom.ker R.d_ε) j) (by rw [mapH_hom]; exact mapH_bijective R.isoOn j)

def shift : ∀ i j n : ℕ, j + i = n → ((ker (d i)).H j ⟶ M.H n)
  | 0, j, _, rfl => (R.start j).inv
  | i + 1, j, n, e => (R.short i).delta j ≫ shift i (j + 1) n (by omega)

theorem shift_bijOn (H : ∀ i j, ((L i).H (j + 1)).deg g = ⊥) : ∀ (i j n : ℕ) (e : j + 1 + i = n),
    Set.BijOn (R.shift i (j + 1) n e).hom (((ker (d i)).H (j + 1)).deg g) ((M.H n).deg g)
  | 0, j, _, rfl => ⟨fun _ => Hom.map_mem _, (equiv (R.start _).symm).injective.injOn, fun c h => exists_preimage _ h ((equiv (R.start _).symm).surjective c)⟩
  | i + 1, j, n, e => (shift_bijOn H i (j + 1) n (by omega)).comp (f := (R.short i).δ (j + 1)) <| by
    refine ⟨fun _ => (R.short i).δ_mem, fun a ha b hb e => ?_, fun c h => (R.short i).exists₁ h ((H i _).le ((mapH _ _).map_mem h))⟩
    obtain ⟨c, hc, e⟩ := (R.short i).exists₃ (sub_mem ha hb) (by rw [map_sub, e, sub_self])
    rw [← sub_eq_zero, ← e, show c = 0 from (H i j).le hc, map_zero]

def cls (i : ℕ) : ker (d i) ⟶ M.H i := toH _ ≫ R.shift i 0 i (zero_add i)

variable (H : ∀ i, (L i).Good g)
include H

theorem exists_cls {i : ℕ} {c : X.H i M} (h : c ∈ (M.H i).deg g) : ∃ z ∈ (ker (d i)).deg g, R.cls i z = c := by
  obtain ⟨b, hb, rfl⟩ : ∃ b ∈ ((ker (d i)).H 0).deg g, R.shift i 0 i (zero_add i) b = c := by
    obtain _ | i := i
    · exact ⟨_, (R.start 0).hom.map_mem h, inv_hom_apply (R.start 0) c⟩
    obtain ⟨a, ha, rfl⟩ := (R.shift_bijOn (fun i => (H i).higher) i 0 _ (add_comm ..)).surjOn h
    obtain ⟨b, hb, rfl⟩ := (R.short i).exists₁ ha (((H i).higher _).le ((mapH _ _).map_mem ha))
    exact ⟨b, hb, by rw [shift, hom_comp, LinearMap.comp_apply, ShortExact.delta_hom]⟩
  obtain ⟨z, hz, rfl⟩ := (H i).exists_ker (H _) (d i) hb
  exact ⟨z, hz, by rw [cls, hom_comp, LinearMap.comp_apply, toH_hom]⟩

theorem cls_zero_eq_zero {z : ker (d 0)} (h : z ∈ (ker (d 0)).deg g) (e : R.cls 0 z = 0) : z = 0 :=
  Subtype.ext <| (H 0).eq_zero h <| map_mem_torsion (d 0).hom.ker.subtype <| toH_eq_zero.1 <| (equiv (R.start 0).symm).map_eq_zero_iff.1 e

theorem cls_eq_zero {i : ℕ} {z : ker (d (i + 1))} (h : z ∈ (ker (d (i + 1))).deg g) : R.cls (i + 1) z = 0 ↔ ∃ x ∈ (L i).deg g, d i x = z := by
  have hz := (toH _).map_mem h
  refine ⟨fun e => ?_, fun ⟨x, _, e⟩ => ?_⟩
  · obtain ⟨b, hb, e⟩ := (R.short i).exists₃ hz <|
      (R.shift_bijOn (fun i => (H i).higher) i 0 _ (add_comm ..)).injOn ((R.short i).δ_mem hz) (zero_mem _) (e.trans (map_zero _).symm)
    obtain ⟨x, hx, rfl⟩ := (H i).exists hb
    exact ⟨x, hx, (H _).bijOn.injOn ((d i).map_mem hx) h (congrArg (X.mapH 0 (d (i + 1)).hom.ker.subtype) e)⟩
  · refine (congrArg (R.shift i 1 _ (add_comm ..)).hom (((R.short i).exact₃ 0 _).2 ⟨X.toH _ x, ?_⟩)).trans (map_zero _)
    exact congrArg (X.toH (ker (d (i + 1)))) (Subtype.ext e : lift (d i) _ (R.d_d i) x = z)

end Resolves
end RamanujanBound.Variety.Mod
