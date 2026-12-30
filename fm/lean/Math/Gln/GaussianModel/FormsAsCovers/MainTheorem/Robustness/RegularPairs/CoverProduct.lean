import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.FreeCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.RelationInverseImage

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.RegularPairs
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt)
open scoped ENNReal NNReal
open Diagonal (Native gauge_eq_Rk)
open Summit.Free (rows)

variable {P κ : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H h : (convex P).Convex} {r : ℝ} {pos : 0 < r} {u : P → ℝ} {M : Bool → Y.Mod H}
  {L : ∀ k, Flat fun _ => M k} (φ : ∀ k, Cover pos u (Over.spread (L k).mod)) {a b : Deg H} (R : ∀ a, Submodule Y.Cᵐᵒᵖ ((Covers.total M).obj a)) (k : Bool)

theorem mem_of_eq {Λ V : Type} [Ring Λ] [AddCommGroup V] [Module Λ V] (S : Submodule Λ V) {x y} (e : x = y) (m : y ∈ S) : x ∈ S := e ▸ m

theorem into_injective : Function.Injective (into Y pos k) := Pi.single_injective (M := fun _ => Summit.Free.FreeAmbientModule Y pos) k

theorem quotient_into [NeZero d] {T : Diagonal.PartialClassEmbedding.Test (X.self.all.axes h)} {g : κ → Deg h} {N δ m η ζ Γ Z x} (plain : T.IsPlain) (q : (Native.free Y pos).Quotient T g N δ m η ζ Γ Z x) :
    (two Y pos).Quotient T g N δ m η ζ (fun D => (Γ D).map (into Y pos k)) (fun D => (Z D).map (into Y pos k)) x := by
  have comm s v : into Y pos k ((Native.free Y pos).y s v) = (two Y pos).y s (into Y pos k v) := Pi.single_smul' k (Diagonal.PartialClassEmbedding.groundFn Y.flat s) v
  have acts : Diagonal.PartialClassEmbedding.Commutes ((Native.free Y pos).action h).hom ((two Y pos).action h).hom (into Y pos k) := fun _ _ => by rw [action_eq, action_eq, comm]
  have ker := LinearMap.ker_eq_bot.2 (into_injective (Y := Y) (pos := pos) k)
  have tame {Z x} (t : (Native.free Y pos).Tame T N δ m η Z x) : (two Y pos).Tame T N δ m η (fun D => (Z D).map (into Y pos k)) x := by
    have keeps := t.keeps.toSpace (X.self.all.axes h)
    have size D := Submodule.map_bot (into Y pos k) ▸ (Grand.ParametrisedFamilies.gauge _).map_le (into Y pos k) (Z D) ⊥
    have fin D := ne_top_of_le_ne_top (t.finite D) (size D)
    refine ⟨⟨fun _ _ s m _ ⟨v, o, e⟩ => ⟨_, t.maps s m o, e ▸ comm _ v⟩, fin⟩, ⟨fun _ _ => fin _, fun a p q => ?_⟩, t.has.map acts (plain.acts _) (by rw [ker, Gauge.self]),
      fun n o => (Gauge.map_le ..).trans (t.margin n o), (size _).trans t.bounded⟩
    exact (keeps.koszulIrregularity_map_ker (fun _ => acts _) a).2.trans (add_le_of_le_of_nonpos (t.fair.flaw a p q)
      (((keeps.ker (ρ' := ((two Y pos).action h).hom.comp (X.self.all.axes h).toSpace.ring) fun _ => acts _).flaw_le_two_pow_mul (c := 0) (by simp [ker])).trans (mul_zero _).le))
  exact ⟨q.tame.imp fun _ => .imp tame tame, fun D => Submodule.map_mono (q.le D), fun j D => Submodule.map_mono (q.kills j D), fun n o => (Gauge.map_le ..).trans (q.size n o)⟩

def lifts : Lifts (both L) (two Y pos).y where
  F a := .of _ (Bool → rows Y pos (a.1 + u))
  ι _ := .piMap fun _ => Submodule.subtype _
  ψ a := .piMap fun k => (φ k).val a
  injective _ := Subtype.val_injective.comp_left
  acts a b := by
    rintro _ ⟨s, m, rfl⟩
    replace m := Diagonal.PartialClassEmbedding.ground_mem Y.flat m
    have e := Diagonal.PartialClassEmbedding.fn_ground Y.flat s
    refine ⟨.piMap fun _ => (Summit.Free.times pos (Y.flat.fn _)).restrict fun _ => smul_mem pos m, LinearMap.ext fun v => funext fun k => congrArg (· • (v k).1) e,
      LinearMap.ext fun v => funext fun k => ((φ k).comm m (v k)).trans ((Covers.mul_next (L k) m _).trans ?_)⟩
    rw [e]; rfl

theorem range_lifts (a) : ((lifts φ).ι a).range = .pi .univ fun _ => rows Y pos (a.1 + u) :=
  le_antisymm (fun _ ⟨v, e⟩ k _ => e ▸ (v k).2) fun v m => ⟨fun k => ⟨v k, m k trivial⟩, rfl⟩

theorem into_mem {v} (m : Pi.single (M := fun k => (Over.spread (L k).mod).obj a) k ((φ k).val a v) ∈ ((both L).l a).lim fun _ => R a) : into Y pos k v.1 ∈ (lifts φ).pre R a :=
  ⟨Pi.single (M := fun _ => rows Y pos (a.1 + u)) k v, mem_of_eq (((both L).l a).lim fun _ => R a) (funext (Pi.apply_single (fun k => (φ k).val a) (fun _ => map_zero _) k v)) m,
    funext (Pi.apply_single (fun _ => Subtype.val) (fun _ => rfl) k v)⟩

theorem onto_pre : Rk ((rows Y pos (a.1 + u)).map (into Y pos k)) (((lifts φ).pre R a).map (side Y pos k)) ≤
    Exact.projectionDefect (V := fun k => (M k).obj a) Rk k (R a) + ∑ j, Rk ⊤ ((φ j).val a).range := by
  let S := ((both L).l a).lim fun _ => R a
  refine (Rk.mono_left (Submodule.map_mono (Submodule.map_subtype_top _).ge)).trans ?_
  rw [← Submodule.comap_top ((φ k).val a), ← Rk.pi, Submodule.pi_top]
  refine (Rk.anti_right ?_).trans ((Rk.map_le ..).trans ((Rk.map_le ..).trans ((Rk.comap_le _ _ ((S ⊓ .pi .univ fun j => ((φ j).val a).range).map (.proj k))).trans
    ((Rk.triangle ..).trans (add_le_add (isoDefect_limit_inverseImage_le L _ k).1 ((Rk.map_le ..).trans ((Rk.self_inf ..).trans_le (Rk.mono_left le_top))))))))
  rintro _ ⟨_, ⟨v, ⟨x, ⟨m, range⟩, e⟩, rfl⟩, rfl⟩
  choose w o using fun j => range j trivial
  refine ⟨_, ⟨Function.update w k v, mem_of_eq (((both L).l a).lim fun _ => R a) (funext fun j => ?_) m, rfl⟩, congrArg (into Y pos k ·.1) (Function.update_self k v w)⟩
  cases j <;> cases k <;> first | exact e.symm | exact o _

theorem eq_into {v} (z : v ∈ (side Y pos k).ker) : into Y pos (!k) (v !k) = v := by
  have e : v k = 0 := into_injective k (z.trans (map_zero _).symm)
  ext j; cases j <;> cases k <;> simp [e]

theorem ker_pre : Rk ((lifts φ).pre R a ⊓ (side Y pos k).ker) (((φ !k).ker a).map (into Y pos !k)) ≤ Exact.projectionDefect (V := fun k => (M k).obj a) Rk k (R a) := by
  refine (Rk.mono_left ?_).trans ((Rk.map_le ..).trans ((Rk.map_le ..).trans ((Rk.comap_le ((φ !k).val a) ..).trans (isoDefect_limit_inverseImage_le L _ k).2)))
  rintro _ ⟨⟨v, m, rfl⟩, z⟩
  refine ⟨_, ⟨v !k, mem_of_eq (((both L).l a).lim fun _ => R a) (funext fun j => ?_) m, rfl⟩, eq_into k z⟩
  have e : (φ k).val a (v k) = 0 := (congrArg _ (Subtype.ext (into_injective k (z.trans (map_zero _).symm)))).trans (map_zero _)
  cases j <;> cases k <;> first | exact e.symm | rfl

end FormsAsCovers.Summit.Robustness.RegularPairs
