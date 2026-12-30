import Gln.GaussianModel.Ramanujan.Cycles.Tor.Acyclic

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Tor Filter Finset
variable {k k' : Type} [Field k] [CommRing k'] {X : Variety k} {Y : Variety k'} {T : X.RightExact Y}
  {S E : Set Y.Point} {K : X.Chain} {B : Type*} [AddCommGroup B] {l : Y.Mod → B}

namespace RightExact
variable {U V W : X.Mod} {u : U ⟶ V} {v : V ⟶ W} {i N : ℕ}

variable (T l) in
def higher (N : ℕ) (V : X.Mod) : B := ∑ i ∈ range N, (-1 : ℤ) ^ i • l (T.tor V (i + 1))

theorem altSum_tor (z : ∀ i ≥ N + 1, l (T.tor V i) = 0) : altSum l (T.tor V) = l (T.obj V) - T.higher l N V := by
  simp [altSum_eq_sum z, sum_range_succ', higher, pow_succ, sub_eq_neg_add]

theorem null_of_null (h : X.Null V) (i : ℕ) : Y.Null (T.tor V i) :=
  (T.tor V i).null_iff.2 (Set.subset_empty_iff.1 (by simpa only [h.supp_eq, Set.preimage_empty] using T.supp_tor V i))

theorem on_ker (s : Short u v) (h : (T.tor W 1).IsCoherentSupportedIn S) : (Mod.ker (T.map u)).IsCoherentSupportedIn S := by
  obtain ⟨δ, -, b⟩ := T.exists_onto_ker s 0
  exact h.of_surjective δ b

theorem isExt_ker (s : Short u v) : Mod.IsExt (Mod.ker (T.map u)) (T.obj U) (Mod.ker (T.map v)) :=
  have e := T.exact s.exact s.surj
  ⟨Mod.incl .., Mod.lift (T.map u) _ e.apply_apply_eq_zero, Subtype.val_injective,
    fun m => Subtype.ext_iff.trans (LinearMap.exact_subtype_ker_map _ m), fun m => ((e m.1).1 m.2).imp fun _ => Subtype.ext⟩

variable [IsNoetherianRing Y.A]

theorem on_left (s : Short u v) (hV : (T.tor V i).IsCoherentSupportedIn S) (hW : (T.tor W (i + 1)).IsCoherentSupportedIn S) : (T.tor U i).IsCoherentSupportedIn S := by
  obtain ⟨δ, -, b⟩ := T.exists_connecting s i
  exact hW.of_exact hV δ _ b

theorem on_middle (s : Short u v) (hU : (T.tor U i).IsCoherentSupportedIn S) (hW : (T.tor W i).IsCoherentSupportedIn S) : (T.tor V i).IsCoherentSupportedIn S :=
  hU.of_exact hW _ _ (T.exact_torMap s i)

theorem higher_add (s : Short u v) (hl : IsAdditive S l) (hU : ∀ i, (T.tor U (i + 1)).IsCoherentSupportedIn S) (hW : ∀ i, (T.tor W (i + 1)).IsCoherentSupportedIn S) (N : ℕ) :
    T.higher l N U - T.higher l N V + T.higher l N W = l (Mod.ker (T.map u)) - (-1 : ℤ) ^ N • l (Mod.ker (T.torMap u N)) := by
  induction N with
  | zero => rw [pow_zero, one_smul]; exact Eq.trans (by simp [higher]) (sub_self _).symm
  | succ i ih =>
    obtain ⟨δ, a, b⟩ := T.exists_onto_ker s i
    have e₁ := hl.ker_add_image (hU i) (T.torMap u _)
    have e₂ := hl.image_add_image (on_middle s (hU i) (hW i)) _ _ (.of_exact (T.exact_torMap s _))
    have e₃ := hl.image_add_image (hW i) _ _ (.of_exact a)
    rw [hl.image_of_surjOn ((hW i).of_surjective δ b) δ (.of_surjective b)] at e₃
    simp only [higher, sum_range_succ] at ih ⊢
    linear_combination (norm := module) ih - (-1 : ℤ) ^ i • (e₁ - e₂ + e₃)

theorem altSum_tor_add (s : Short u v) (hl : IsAdditive S l) (hU : FinOn S (T.tor U)) (hW : FinOn S (T.tor W)) :
    altSum l (T.tor V) = altSum l (T.tor U) + altSum l (T.tor W) := by
  obtain ⟨N, z⟩ := eventually_atTop.1 (hU.null.and hW.null)
  have e := higher_add s hl (fun _ => hU.each _) (fun _ => hW.each _) N
  rw [hl.null (V := Mod.ker (T.torMap u N)) ((z N le_rfl).1.sub _)] at e
  rw [altSum_tor (N := N) (V := U) fun i _ => hl.null (z i (by omega)).1, altSum_tor (N := N) (V := W) fun i _ => hl.null (z i (by omega)).2,
    altSum_tor (N := N) fun i _ => hl.null ((z i (by omega)).1.of_exact (z i (by omega)).2 (T.exact_torMap s i)),
    hl.ext (V := T.obj V) (on_middle s (hU.each 0) (hW.each 0)) (short_ker (T.surj s.surj)).isExt, hl.ext (V := T.obj U) (hU.each 0) (isExt_ker s)]
  linear_combination (norm := module) e

section
variable (a : ∀ n i, (T.tor (K.obj n) (i + 1)).IsCoherentSupportedIn E) (b : ∀ n i, N ≤ n + i → (T.tor (K.H n) i).IsCoherentSupportedIn E)
include a b

theorem on_cokernel (s : K.Split) (n i : ℕ) (le : N ≤ n + i + 1) : (T.tor (s.C n) (i + 1)).IsCoherentSupportedIn E := by
  induction n generalizing i with
  | zero => exact (T.like_tor (S := .univ) (.of_iso s.first.some) _).on (b _ _ le)
  | succ n ih =>
    obtain ⟨j, hj⟩ := s.next n
    exact on_middle hj (b _ _ le) (on_left (s.short n) (a n i) (ih _ (by omega)))

theorem on_map (n : ℕ) (le : N ≤ n) : ((K.map T.1).H n).IsCoherentSupportedIn E := by
  obtain ⟨s⟩ := K.nonempty_split
  cases n with
  | zero => exact (Mod.Like.of_iso (T.mapIso s.first.some ≪≫ (s.first_map T).some.symm)).on (b 0 0 le)
  | succ n =>
    obtain ⟨j, hj⟩ := s.next n
    exact .middle (.right (b _ 0 le) (isExt_ker hj)) (on_ker (s.short n) (on_cokernel a b s n 0 le)) (s.next_map T n)

end

theorem key {N : ℕ} (hl : IsAdditive S l) (le : E ⊆ S) (z : ∀ V : Y.Mod, V.IsCoherentSupportedIn E → l V = 0) (a : ∀ n i, (T.tor (K.obj n) (i + 1)).IsCoherentSupportedIn E)
    (h : ∀ n i, (T.tor (K.H n) i).IsCoherentSupportedIn S) (b : ∀ n i, N ≤ n + i → (T.tor (K.H n) i).IsCoherentSupportedIn E) :
    (∀ n, ((K.map T.1).H n).IsCoherentSupportedIn S) ∧ (∀ n ≥ N, ((K.map T.1).H n).IsCoherentSupportedIn E) ∧
      altSum l (K.map T.1).H = altSum (fun V => altSum l (T.tor V)) K.H := by
  have a' n i := (a n i).mono le
  have o n := on_map a' (fun n i _ => h n i) n le_rfl
  refine ⟨o, on_map a b, ?_⟩
  obtain ⟨s⟩ := K.nonempty_split
  have oC n i := on_cokernel a' (fun n i _ => h n i) s n i le_rfl
  have oB n i := on_left (s.short n) (a' n i) (oC n _)
  have eH n := altSum_tor (N := N + 1) fun i _ => z _ (b n i (by omega))
  have e m : ∑ n ∈ range (m + 1), (-1 : ℤ) ^ n • l ((K.map T.1).H n) =
      ∑ n ∈ range (m + 1), (-1 : ℤ) ^ n • altSum l (T.tor (K.H n)) + (-1 : ℤ) ^ m • T.higher l (N + 1) (s.C m) := by
    induction m with
    | zero =>
      have e₁ := (Mod.Like.of_iso (T.mapIso s.first.some ≪≫ (s.first_map T).some.symm)).apply_eq hl (h 0 0)
      have e₂ : T.higher l (N + 1) (K.H 0) = T.higher l (N + 1) (s.C 0) :=
        sum_congr rfl fun i _ => congrArg _ ((T.like_tor (S := .univ) (.of_iso s.first.some) _).apply_eq hl (h ..))
      rw [sum_range_one, sum_range_one, eH, e₁, e₂]; module
    | succ n ih =>
      obtain ⟨j, hj⟩ := s.next n
      have e₁ := higher_add (s.short n) hl (oB n) (oC n) (N + 1)
      have e₂ := higher_add hj hl (fun _ => h ..) (oB n) (N + 1)
      rw [z (Mod.ker (T.torMap _ _)) ((on_left (s.short n) (a n N) (on_cokernel a b s n _ (by omega))).sub _),
        show T.higher l _ (K.obj n) = 0 from sum_eq_zero fun i _ => by rw [z _ (a n i), smul_zero]] at e₁
      rw [z (Mod.ker (T.torMap _ _)) ((b (n + 1) (N + 1) (by omega)).sub _)] at e₂
      rw [sum_range_succ, ih, sum_range_succ _ (n + 1), eH (n + 1), hl.ext (o _) (s.next_map T n), hl.ext (V := T.obj (K.H _)) (h _ 0) (isExt_ker hj)]
      linear_combination (norm := module) (-1 : ℤ) ^ n • (e₁ - e₂)
  rw [altSum_eq_sum (N := N + 1) fun n _ => z _ (on_map a b n (by omega)), e,
    show T.higher l _ (s.C N) = 0 from sum_eq_zero fun i _ => by rw [z _ (on_cokernel a b s N i (by omega)), smul_zero], smul_zero, add_zero]
  exact (altSum_eq_sum (l := fun V => altSum l (T.tor V)) fun n _ => altSum_eq_zero fun i => z _ (b n i (by omega))).symm

theorem exists_bound (h : ∀ n, FinOn S (T.tor (K.H n))) (b : ∀ᶠ n in atTop, X.Null (K.H n)) :
    ∃ N, ∀ n i, N ≤ n + i → (T.tor (K.H n) i).IsCoherentSupportedIn E := by
  obtain ⟨M, b⟩ := eventually_atTop.1 b
  obtain ⟨N, z⟩ := eventually_atTop.1 ((range M).eventually_all.2 fun n _ => (h n).null)
  refine ⟨M + N, fun n i le => .of_null ?_⟩
  obtain c | c := le_or_gt M n
  exacts [null_of_null (b n c) i, z i (by omega) n (mem_range.2 c)]

variable (a : ∀ n, T.Acyclic .univ (K.obj n)) (h : ∀ n, FinOn S (T.tor (K.H n))) (b : ∀ᶠ n in atTop, X.Null (K.H n))
include a h b

theorem finOn_map : FinOn S (K.map T.1).H :=
  let ⟨N, z⟩ := exists_bound (E := ∅) h b
  ⟨fun n => on_map (fun n i => .of_null ((a n).null i)) (fun n i _ => (h n).each i) n le_rfl,
    eventually_atTop.2 ⟨N, fun n le => (on_map (fun n i => .of_null ((a n).null i)) z n le).null⟩⟩

theorem altSum_map (hl : IsAdditive S l) : altSum l (K.map T.1).H = altSum (fun V => altSum l (T.tor V)) K.H :=
  let ⟨_, z⟩ := exists_bound (E := ∅) h b
  (key hl S.empty_subset (fun _ o => hl.null o.null) (fun n i => .of_null ((a n).null i)) (fun n => (h n).each) z).2.2

end RightExact

theorem RightExact.like_tor_twist {T T' : X.RightExact Y} {K K' : X.Chain} {V V' : X.Mod} {e : K.obj 0 ⟶ V} {e' : K'.obj 0 ⟶ V'} {d : Y.G}
    (r : K.Resolves e .univ) (r' : K'.Resolves e' .univ) (fl : ∀ n, Module.Flat X.A (K.obj n)) (fl' : ∀ n, Module.Flat X.A (K'.obj n))
    (u : (K'.map T'.1).Hom ((K.map T.1).map (Mod.twistFunctor d))) (b : ∀ n, Bijective (u.app n).hom) (i : ℕ) :
    Mod.Like .univ (T'.tor V' i) ((T.tor V i).twist d) := by
  obtain ⟨P, p, q, hp, hq⟩ := r.like_tor (T := T) (Set.mapsTo_univ _ .univ) (fun n => acyclic_of_flat (fl n)) i
  exact (r'.like_tor (Set.mapsTo_univ ..) (fun n => acyclic_of_flat (fl' n)) i).trans <| (u.like (fun n => .of_bijective (b n)) i).trans <|
    .trans (.of_iso ((K.map T.1).nonempty_iso_map (Mod.twistFunctor d) (fun _ _ => id) i).some) ⟨_, Mod.twistMap q d, Mod.twistMap p d, hq, hp⟩

theorem Chain.Resolves.twist {V : X.Mod} {e : K.obj 0 ⟶ V} {S} (r : K.Resolves e S) (d : X.G) : (K.twist d).Resolves (Mod.twistMap e d) S :=
  ⟨r.1, r.2, r.3, r.4⟩

namespace Map
open RightExact
variable {k' k'' : Type} [Field k'] [CommRing k''] {Y : Variety k'} {W : Variety k''} {S : Set W.Point} {l : W.Mod → B}
  (f : Map Y X) (g : Map W Y) {V : X.Mod}

theorem like_tor_twist (V : X.Mod) (d : X.G) (i : ℕ) : Mod.Like .univ (f.tor (V.twist d) i) ((f.tor V i).twist (f.deg d)) := by
  obtain ⟨K, e, fl, -, -, -, r⟩ := V.exists_flat_chain
  exact RightExact.like_tor_twist (r _) ((r _).twist d) fl fl ⟨fun n => (f.pullTwist (K.obj n) d).hom, fun _ _ => rfl⟩ (fun _ => bijective_id) i

theorem exists_chain (V : X.Mod) : ∃ L : Y.Chain, (∀ n, g.Acyclic .univ (L.obj n)) ∧ (∀ n, Mod.Like .univ (f.tor V n) (L.H n)) ∧
    ∀ n, Mod.Like .univ ((L.map g.rightExact.1).H n) ((f.comp g).tor V n) := by
  obtain ⟨K, e, fl, -, -, -, r⟩ := V.exists_flat_chain
  refine ⟨K.pull f, fun n => acyclic_of_flat (inferInstanceAs (Module.Flat Y.A (f.Pull (K.obj n)))),
    (r _).like_tor (Set.mapsTo_univ ..) fun n => acyclic_of_flat (fl n),
    fun n => (((r _).like_tor (Set.mapsTo_univ ..) (fun n => acyclic_of_flat (fl n)) n).trans ?_).symm⟩
  have c n : (f.pullComp _ g).hom ≫ g.pullMap (f.pullMap (K.d n)) = (f.comp g).pullMap (K.d n) ≫ (f.pullComp _ g).hom := 
    pull_ext _ fun m => (congrArg (g.pullMap (f.pullMap (K.d n))).hom (f.pullComp_toPull _ g rfl m)).trans (f.pullComp_toPull _ g rfl (K.d n m)).symm
  exact Chain.Hom.like (K := K.pull (f.comp g)) (L := (K.pull f).pull g)
    ⟨fun n => (f.pullComp (K.obj n) g).hom, fun n m => congrArg (fun u => u.hom m) (c n)⟩ (fun n => .of_bijective (Mod.equiv (f.pullComp (K.obj n) g)).bijective) n

variable [IsNoetherianRing W.A] (b : ∀ᶠ n in atTop, Y.Null (f.tor V n)) (h : ∀ n, FinOn S (g.tor (f.tor V n)))
include b h

theorem finOn_tor_comp : FinOn S ((f.comp g).tor V) :=
  let ⟨_, a, p, q⟩ := f.exists_chain g V
  (finOn_map a (fun n => (h n).of_like (like_tor _ (p n))) (b.mono fun n => (p n).null)).of_like q

theorem altSum_tor_comp (hl : IsAdditive S l) : altSum l ((f.comp g).tor V) = altSum (fun N => altSum l (g.tor N)) (f.tor V) := by
  obtain ⟨_, a, p, q⟩ := f.exists_chain g V
  have h' n := (h n).of_like (like_tor _ (p n))
  have b' := b.mono fun n => (p n).null
  rw [← (finOn_map a h' b').altSum_like hl q, altSum_map a h' b' hl]
  exact altSum_congr fun n => ((h n).altSum_like hl (like_tor _ (p n))).symm

end Map
end RamanujanBound.Variety
