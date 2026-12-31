import Gln.GaussianModel.Ramanujan.BaseChange.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Compare
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped Classical
variable {n : ℕ} {E : Type} [Field E] [NumberField E] (S : Finset (Place E)) {p : Place E}

def Part := mixedEmbedding.mixedSpace E × ∀ p : S, Loc p.1

instance : CommRing (Part S) := inferInstanceAs (CommRing (_ × _))
instance : TopologicalSpace (Part S) := inferInstanceAs (TopologicalSpace (_ × _))
instance : IsTopologicalRing (Part S) := inferInstanceAs (IsTopologicalRing (mixedEmbedding.mixedSpace E × ∀ p : S, Loc p.1))
instance : T2Space (Part S) := inferInstanceAs (T2Space (_ × _))

def toPart : Adele E →+* Part S := arch.prod (RingHom.pi fun p => ev p.1)

def ofPart (x : Part S) : Adele E := withArch x.1 0 + ∑ p : S, adeleAt p.1 (x.2 p)

@[fun_prop] theorem continuous_toPart : Continuous (toPart S) := continuous_arch.prodMk (continuous_pi fun _ => continuous_ev _)

@[fun_prop] theorem continuous_ofPart : Continuous (ofPart S) :=
  (continuous_withArch continuous_fst continuous_const).add
    (continuous_finsetSum _ fun p _ => continuous_adeleAt.comp ((continuous_apply p).comp continuous_snd))

variable {S} {x y : Adele E}

@[simp] theorem arch_ofPart (x : Part S) : arch (ofPart S x) = x.1 := by simp [ofPart]

theorem ev_ofPart (x : Part S) : ev p (ofPart S x) = if m : p ∈ S then x.2 ⟨p, m⟩ else 0 := by
  rw [ofPart, map_add, ev_withArch, map_zero, zero_add, map_sum]
  split_ifs with m
  · exact (Fintype.sum_eq_single ⟨p, m⟩ fun q ne => ev_adeleAt_ne (fun e => ne (Subtype.ext e.symm)) _).trans (ev_adeleAt _)
  · exact Finset.sum_eq_zero fun q _ => ev_adeleAt_ne (ne_of_mem_of_not_mem q.2 m).symm _

@[simp] theorem toPart_ofPart (x : Part S) : toPart S (ofPart S x) = x := Prod.ext (arch_ofPart x) (funext fun p => (ev_ofPart x).trans (dite_eq_left p.2))

theorem part_ext (e : toPart S x = toPart S y) (f : ∀ p ∉ S, ev p x = ev p y) : x = y :=
  Adele.ext congr($e.1) fun p => if m : p ∈ S then congr($e.2 ⟨p, m⟩) else f p m

variable (S) in
def spread : GL (Fin n) (Part S) →* GA n E := Units.map
  { toFun g := 1 + (g - 1).map (ofPart S)
    map_one' := Matrix.ext fun i j => part_ext (S := S) (by simp) fun p m => by simp [ev_ofPart, m]
    map_mul' g h := Matrix.ext fun i j => part_ext (S := S) (by simp [mul_apply, one_apply]) fun p m => by simp [ev_ofPart, m, mul_apply, one_apply] }

theorem spread_apply (g : GL (Fin n) (Part S)) (i j) : spread S g i j = (if i = j then 1 else 0) + ofPart S (g i j - if i = j then 1 else 0) := rfl

@[fun_prop] theorem continuous_spread : Continuous (spread (n := n) S) :=
  Continuous.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map (continuous_ofPart S)))

variable (S) in
abbrev compPart : GA n E →* GL (Fin n) (Part S) := GeneralLinearGroup.map (toPart S)

@[simp] theorem compPart_spread (g : GL (Fin n) (Part S)) : compPart S (spread S g) = g := by ext; simp [spread_apply]

theorem comp_spread (m : p ∉ S) (g : GL (Fin n) (Part S)) : comp p (spread S g) = 1 := by
  ext : 2; simp [Cusp.comp_apply, spread_apply, ev_ofPart, m, one_apply]

variable (S) in
def trunc (g : GA n E) : GA n E := spread S (compPart S g)

variable {g : GA n E} {f : GA n E → ℂ}

@[simp] theorem compArch_trunc : compArch (trunc S g) = compArch g := by
  ext i j : 2; exact congr(($(compPart_spread (compPart S g)) i j).1)

theorem comp_trunc : comp p (trunc S g) = if p ∈ S then comp p g else 1 := by
  split_ifs with m
  · ext i j : 2; exact congr(($(compPart_spread (compPart S g)) i j).2 ⟨p, m⟩)
  · exact comp_spread m _

theorem tendsto_trunc (g : GA n E) : Tendsto (trunc · g) atTop (𝓝 g) := by
  have key (g : GA n E) : Tendsto (fun S => (trunc S g).1) atTop (𝓝 g.1) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_sub_nhds_zero_iff.1 (hasBasis_small.tendsto_right_iff.2 fun N ne => ?_)
    have fin := eventually_cofinite.1 ((eventually_norm_nat E ne).and (eventually_norm_le ((1 : GA n E) i j - g i j)))
    refine (eventually_ge_atTop fin.toFinset).mono fun S l => ⟨by simp [← compArch_apply], fun p => ?_⟩
    rw [map_sub, ← Cusp.comp_apply, comp_trunc]
    split_ifs with m
    · simp [Cusp.comp_apply]
    · obtain ⟨a, b⟩ := not_not.1 fun h => m (l (fin.mem_toFinset.2 h))
      rwa [a, ← map_one (comp p), Cusp.comp_apply, ← map_sub]
  exact Units.isInducing_embedProduct.tendsto_nhds_iff.2 ((key g).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp (key g⁻¹)))

theorem apply_trunc (c : Continuous f) (u : ∀ p ∉ S, IsUnramified p f) (k : ∀ p ∉ S, comp p g ∈ maximalCompact n p) : f (trunc S g) = f g := by
  have key (T : Finset (Place E)) : f (trunc S g) = f (trunc (T ∪ S) g) := by
    induction T using Finset.induction with
    | empty => rw [Finset.empty_union]
    | insert p T _ ih =>
      rw [ih, Finset.insert_union]
      by_cases m : p ∈ T ∪ S
      · rw [Finset.insert_eq_of_mem m]
      have s : p ∉ S := fun h => m (Finset.mem_union_right _ h)
      rw [← u p s _ (k p s)]
      refine congrArg f (GA.ext (by simp) fun q => ?_)
      obtain rfl | ne := eq_or_ne q p
      · simp [comp_trunc, -Finset.mem_union, m]
      · simp [comp_trunc, ne]
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_ge_atTop S).mono fun T l => ?_)) ((c.tendsto g).comp (tendsto_trunc g))
  exact (key T).trans (by rw [Finset.union_eq_left.2 l]; rfl)

theorem compact_spread (k : HasCompactSupport f) : HasCompactSupport fun g => f (spread S g) :=
  k.comp_isClosedEmbedding (Function.LeftInverse.isClosedEmbedding compPart_spread (continuous_toPart S).generalLinearGroup_map continuous_spread)

end RamanujanBound.Change.Compare
