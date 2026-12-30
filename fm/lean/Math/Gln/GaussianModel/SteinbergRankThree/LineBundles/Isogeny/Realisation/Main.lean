import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.ReadingsChargedBits
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.Conditioning
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.Extensions
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.CountableRealisation
import Gln.GaussianModel.SteinbergRankThree.Labels.AmbientField.Origin
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.FiniteExtension
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter
variable {t : ℚ}

def GivesCopies (K : Lin) [Ranked K] (t : ℚ) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι],
  ∃ (L : Lin) (_ : Ranked L), Derived K L ∧ ∃ (param i : Op L) (u : ι → Coeffs (Op L)), param * t.den = t.num ∧ AreCopies param i u

namespace World
variable {K L : Lin}

theorem exists_shared [Ranked K] (h : GivesCopies K t) : ∃ (L : Lin) (_ : Ranked L), Derived K L ∧ Nonempty (Shared L t) := by
  choose M _ d τ i u e c using fun n => h (Fin (n + 1))
  choose x z using fun n j => coeffs_surjective (u n j)
  obtain ⟨L, _, ⟨Λ⟩⟩ := Ultra.exists (hyperfilter ℕ) M
  obtain ⟨f, lim⟩ := exists_ultraHom Λ
  refine ⟨L, _, .ultra d Λ, ⟨f τ, f i, fun j v => f fun n => x n (.ofNat _ j) v, ?_, fun g => ?_⟩⟩
  · rw [← map_natCast f, ← map_mul, ← map_intCast f]; exact congrArg f (funext e)
  refine areCopies_of_forall (fun n : {n // ∀ j, g j ≤ n} => Pi.evalRingHom (fun n => Op (M n)) n) f (u := fun j => coeffs fun v n => x n (.ofNat _ (g j)) v)
    (fun A b h => le_of_tendsto (lim A) (Nat.hyperfilter_le_atTop ((eventually_all.2 fun j => eventually_ge_atTop (g j)).mono fun n l => h ⟨n, l⟩))) fun ⟨n, l⟩ => ?_
  have := (c n).subfamily ⟨fun j => .ofNat _ (g j), fun _ _ => by simp [-Fin.ofNat_eq_cast, Fin.ext_iff, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (l _))]⟩
  simpa only [← z] using! this

def Shared.map [Ranked K] [Ranked L] (S : Shared K t) (φ : Emb K L) : Shared L t :=
  ⟨Op.mapHom φ.toHom S.param, Op.mapHom φ.toHom S.i, fun n v => Op.mapHom φ.toHom (S.x n v),
    by rw [← map_natCast (Op.mapHom φ.toHom), ← map_mul, S.param_mul, map_intCast], fun e => (areCopies_map φ).2 (S.areCopies e)⟩

theorem Shared.exists_part [Ranked K] [Ranked L] (S : Shared K t) (h : Realises L K) : ∃ (N : Lin) (_ : Ranked N) (_ : Emb N L), Nonempty (Shared N t) := by
  obtain ⟨τ, i, x, e, c⟩ := S
  obtain ⟨N, _, φ, ψ, h⟩ := h.exists_part fun v : Bool ⊕ ℕ × Slot => (v.elim (cond · τ i) x.uncurry).graph
  choose y h using fun v => exists_op φ (h v)
  obtain rfl : Op.mapHom _ _ = τ := h (.inl true)
  obtain rfl : Op.mapHom _ _ = i := h (.inl false)
  obtain rfl : (fun n v => Op.mapHom _ _) = x := funext₂ fun n v => h (.inr (n, v))
  exact ⟨N, _, ψ, ⟨y (.inl true), y (.inl false), fun n v => y (.inr (n, v)), mapHom_injective φ (by rwa [map_mul, map_natCast, map_intCast]),
    fun e => (areCopies_map φ).1 (c e)⟩⟩

variable [World L]

theorem exists_over [Large L] (free : ∀ (n : ℕ) (v : L.M), n ≠ 0 → n • v = 0 → v = 0) (h : GivesCopies (constants L).lin t) :
    ∃ (L' : Lin) (_ : World L'), (Neutral : Class L').HasSwaps ∧ Nonempty (First.Carry L L') ∧ Nonempty (Over (Neutral : Class L') t) := by
  obtain ⟨K, _, d, ⟨S⟩⟩ := exists_shared h
  obtain ⟨N, _, φ, ⟨S⟩⟩ := S.exists_part (realises d)
  let ψ := (TestsBoundedBy.move (HardSubspace₂.Charges.block 0)).comp ((constants L).incl.toEmb.comp φ)
  refine (S.map ψ).exists_realisation_hasSwaps (fun a m => ?_) (sub_eq_zero.1 (Op.ext fun v => free _ _ t.den_ne_zero ?_))
  · obtain ⟨b, rfl⟩ : ∃ b, a = Op.mapHom ψ.toHom b := by obtain h | h | ⟨_, _, _, h⟩ := m <;> exact ⟨_, h⟩
    have n := Split.size_zero.1 (Split.size_move (HardSubspace₂.Charges.block 0) (a := asEnd (b.map ((constants L).incl.toEmb.comp φ).toHom))
      (Split.size_zero.2 ((mem_opsIn (P := Neutral)).2 (by rw [Op.graph_map]; exact (constants L).incl_mem _))))
    rw [Class.HasMap, Hom.onEnd_apply, ← Hom.map_graph, graph_asEnd, Op.graph_map] at n
    rw [Op.mapHom_apply, Op.graph_map]
    exact ⟨n, On.mono (Split.on_move ..) (Set.range_subset_iff.2 fun s => congr($(HardSubspace₂.Charges.blocks.symm_apply_apply (0, s)).1))⟩
  · have : t.den • ((S.map ψ).param * (S.map ψ).i - (S.map ψ).i * (S.map ψ).param) = 0 := by
      rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, nsmul_eq_mul', Shared.param_mul, Int.cast_comm, sub_self]
    rw [← natCast_zsmul, ← Op.intCast_apply, ← Op.mul_apply, Int.cast_natCast, ← nsmul_eq_mul, this]; rfl

theorem torsionFree {τ : Scale} (𝓦 : Wide τ ℚ L) (n : ℕ) (v : L.M) (z : n ≠ 0) (h : n • v = 0) : v = 0 := by
  obtain ⟨f, e⟩ : ∃ f : L.Map Unit Unit, n • f = 1 := ⟨Adic.Scalars.val (𝓦.scalars Adic.Admissible.const (n⁻¹ : ℚ)), by rw [← map_nsmul, ← map_nsmul]; simp [z]⟩
  have : n • f (fun _ => v) = fun _ => v := congr($e fun _ => v)
  rw [← map_nsmul, show (n • fun _ => v : Unit → L.M) = 0 from funext fun _ => h, map_zero] at this
  exact (congrFun this ()).symm

theorem separating_ext {L' : Lin} [World L'] (φ : Ext L L') : HardSubspace₂.Separating (Neutral : Class L) → HardSubspace₂.Separating (Neutral : Class L') :=
  fun ⟨c, p, sep⟩ => ⟨c, p, fun J ε q => (sep J ε q).mono fun _ h k g => let ⟨X, x, h⟩ := h k g
    ⟨φ X, φ.neutral_iff.2 x, by simpa only [HardSubspace₂.moved, ← φ.map_right, ← φ.map_map, φ.excess_hom_eq] using h⟩⟩

theorem separating_lin : HardSubspace₂.Separating (Neutral : Class L) → HardSubspace₂.Separating (⊤ : Class (constants L).lin) :=
  fun ⟨c, p, sep⟩ => ⟨c, p, fun J ε q => (sep J ε q).mono fun _ h k g => by
    obtain ⟨X, x, h⟩ := h k g
    obtain ⟨Y, rfl⟩ := (constants L).exists_incl x
    exact ⟨Y, trivial, by simpa only [HardSubspace₂.moved, ← (constants L).incl.map_right, ← Hom.map_map, Emb.excess_hom_eq] using h⟩⟩

end World

open Isogeny.World in
theorem exists_origin_over (h : ∀ (K : Lin) [Tensor K] [Complete K] [IsRich K], (∀ (n : ℕ) (v : K.M), n ≠ 0 → n • v = 0 → v = 0) →
    HardSubspace₂.Separating (⊤ : Class K) → GivesCopies K t) : ∃ O : Origin, Nonempty (Over (Neutral : Class O.L) t) := by
  obtain ⟨M₀, _, W, swaps, readings, sep, -⟩ := HasSeparatingModel.out
  obtain ⟨M, _, ψ, -, _⟩ := largeExtensions.exists_large M₀ W.splitting.toPrimeDivisors swaps
  have := ChargedBitReadingsExist.emb ψ.toEmb ψ.map_perm ψ.neutral_iff.2 readings
  have := (World.constants_rich (L := M)).isRich_lin
  replace sep := separating_ext ψ sep
  have free := torsionFree (W.map ψ).rat
  obtain ⟨L, _, swaps, ⟨C⟩, ⟨V⟩⟩ := exists_over free (h _ free (separating_lin sep))
  have readings := hasReadings_of_carry C
  obtain ⟨e, L₀, _, Λ, ⟨G⟩⟩ := Origin.exists_ground (carryFields C (W.map ψ)) swaps (hasCharges L)
  obtain ⟨L₁, _, φ, -, _⟩ := largeExtensions.exists_large L₀ G.Θ.primes (Λ.hasSwaps_neutral fun _ => swaps)
  have := ChargedBitReadingsExist.emb φ.toEmb φ.map_perm φ.neutral_iff.2 (ChargedBitReadingsExist.limit Λ.toEquivariantLimit fun _ => readings)
  exact ⟨⟨_, L₁, _, G.map φ, separating_ext φ ((separating_carry C sep).stretch Λ), fun n => Scale.eventually_stretch.2 (.of_forall fun _ =>
    Nat.hyperfilter_le_atTop ((eventually_ge_atTop (n : ℕ)).mono fun _ l => (Nat.dvd_factorial n.2 l).mul_left _))⟩,
    (V.nonempty_limit Λ).map (·.map φ.toFieldEmbedding fun _ => φ.neutral_iff.2)⟩

end SteinbergRankThree.Isogeny
