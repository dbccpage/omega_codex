#!/usr/bin/env python3
"""LoRA fine-tuning trainer for the NVIDIA Nemotron Model Reasoning Challenge.

Targets nvidia/Nemotron-3-Nano-30B with LoRA adapters on attention projections.
Loads train.csv, formats with chat template + \\boxed{} answers, trains with
trl.SFTTrainer, and packages the adapter into submission.zip.

Usage:
    python lora_trainer.py --train-csv train.csv --output-dir ./lora_output
    python lora_trainer.py --train-csv train.csv --rank 32 --epochs 5 --lr 3e-5
    python lora_trainer.py --dry-run  # Create minimal adapter for validation testing
"""

import argparse
import csv
import json
import os
import sys
import zipfile
from pathlib import Path

MODEL_NAME = "nvidia/Nemotron-3-Nano-30B"
TARGET_MODULES = ["q_proj", "k_proj", "v_proj", "o_proj"]

# Puzzle type keywords matched against lowercase prompt text.
# Order matters: first match wins.
PUZZLE_TYPE_KEYWORDS = [
    ("bit manipulation", "bit_manipulation"),
    ("encryption", "encryption"),
    ("numeral system", "numeral_system"),
    ("unit conversion", "unit_conversion"),
    ("gravitational", "gravitational"),
    ("transformation rules", "symbol_transformation"),
]


def detect_puzzle_type(prompt: str) -> str:
    """Detect puzzle type from prompt text using keyword matching.

    Returns one of: bit_manipulation, encryption, numeral_system,
    unit_conversion, gravitational, symbol_transformation, unknown.
    """
    p = prompt.lower()
    for keyword, ptype in PUZZLE_TYPE_KEYWORDS:
        if keyword in p:
            return ptype
    return "unknown"


def generate_cot_scaffold(puzzle_type: str, answer: str) -> str:
    """Generate a chain-of-thought scaffold tailored to the puzzle type.

    Returns the full assistant response including the \\boxed{answer}.
    """
    scaffolds = {
        "bit_manipulation": (
            "Step 1: This is a bit manipulation puzzle with 8-bit binary numbers.\n"
            "Step 2: I'll compare each input-output pair to find the bitwise operation.\n"
            "Step 3: Testing the rule against all examples to verify.\n"
            "Step 4: Applying the verified rule to the test input."
        ),
        "encryption": (
            "Step 1: This is a text encryption puzzle.\n"
            "Step 2: I'll compare each input word with its output character by character.\n"
            "Step 3: Identifying the letter shift or substitution pattern.\n"
            "Step 4: Applying the rule to decrypt/encrypt the test input."
        ),
        "numeral_system": (
            "Step 1: This is a numeral system conversion puzzle.\n"
            "Step 2: I'll identify which system (Roman, binary, hex, etc.) from the examples.\n"
            "Step 3: Verifying the conversion against all examples.\n"
            "Step 4: Converting the test input."
        ),
        "unit_conversion": (
            "Step 1: This is a unit conversion puzzle.\n"
            "Step 2: I'll calculate the ratio between input and output for each example.\n"
            "Step 3: Determining if it's linear or has an offset.\n"
            "Step 4: Applying the formula to the test measurement."
        ),
        "gravitational": (
            "Step 1: This is a physics puzzle with a hidden gravitational constant.\n"
            "Step 2: I'll back-calculate g from the given examples.\n"
            "Step 3: Verifying the constant against all examples.\n"
            "Step 4: Computing the answer with the hidden g."
        ),
        "symbol_transformation": (
            "Step 1: This is a symbol transformation puzzle.\n"
            "Step 2: I'll map each input symbol to its output across examples.\n"
            "Step 3: Building the complete substitution table.\n"
            "Step 4: Applying the transformation to the test equation."
        ),
    }

    cot = scaffolds.get(puzzle_type, (
        "Step 1: Examining examples to find the hidden pattern.\n"
        "Step 2: Comparing inputs and outputs systematically.\n"
        "Step 3: Verifying the candidate rule.\n"
        "Step 4: Applying the rule to the test input."
    ))

    return f"{cot}\n\nThe answer is \\boxed{{{answer}}}"


def load_train_csv(path: str) -> list[dict]:
    """Load training data from CSV.

    Required columns: id, prompt, answer.
    Optional columns: chain_of_thought (from kaggle_inference.py curation).
    """
    examples = []
    with open(path, "r", encoding="utf-8") as f:
        reader = csv.DictReader(f)
        for row in reader:
            ex = {
                "id": row["id"],
                "prompt": row["prompt"],
                "answer": row["answer"],
            }
            if "chain_of_thought" in row and row["chain_of_thought"]:
                ex["chain_of_thought"] = row["chain_of_thought"]
            examples.append(ex)
    return examples


def format_chat_example(example: dict, tokenizer=None) -> str:
    """Format a training example as a chat turn with \\boxed{} answer.

    Uses tokenizer.apply_chat_template() when a tokenizer is provided.
    Falls back to manual Nemotron template format for dry-run mode.

    Priority for assistant response:
    1. Existing chain_of_thought column (if present) — highest priority
    2. Puzzle-type-aware CoT scaffold (detected from prompt)
    3. Generic fallback CoT scaffold (for unrecognized types)
    """
    system_msg = (
        "You are solving a pattern recognition puzzle. "
        "Identify the hidden rule from the examples and apply it to the test input. "
        "Think step by step, then put your final answer in \\boxed{}."
    )
    user_msg = example["prompt"]

    # Priority: explicit chain_of_thought > auto-generated scaffold
    cot = example.get("chain_of_thought", "")
    if cot:
        assistant_msg = cot
    else:
        puzzle_type = detect_puzzle_type(user_msg)
        assistant_msg = generate_cot_scaffold(puzzle_type, example["answer"])

    messages = [
        {"role": "system", "content": system_msg},
        {"role": "user", "content": user_msg},
        {"role": "assistant", "content": assistant_msg},
    ]

    if tokenizer is not None:
        try:
            return tokenizer.apply_chat_template(messages, tokenize=False)
        except Exception:
            pass

    # Fallback: manual Nemotron template
    return (
        f"<extra_id_0>System\n{system_msg}\n"
        f"<extra_id_1>User\n{user_msg}\n"
        f"<extra_id_1>Assistant\n{assistant_msg}"
    )


def create_dry_run_adapter(output_dir: str, rank: int = 16) -> str:
    """Create a minimal adapter config for validation testing (no GPU required).

    Returns path to submission.zip.
    """
    os.makedirs(output_dir, exist_ok=True)

    adapter_config = {
        "auto_mapping": None,
        "base_model_name_or_path": MODEL_NAME,
        "bias": "none",
        "fan_in_fan_out": False,
        "inference_mode": True,
        "init_lora_weights": True,
        "layers_pattern": None,
        "layers_to_transform": None,
        "lora_alpha": rank * 2,
        "lora_dropout": 0.05,
        "modules_to_save": None,
        "peft_type": "LORA",
        "r": rank,
        "revision": None,
        "target_modules": TARGET_MODULES,
        "task_type": "CAUSAL_LM",
    }

    config_path = os.path.join(output_dir, "adapter_config.json")
    with open(config_path, "w") as f:
        json.dump(adapter_config, f, indent=2)

    # Create a minimal safetensors file (header only, no real weights)
    # This is enough for validate_submission.py structural checks
    safetensors_path = os.path.join(output_dir, "adapter_model.safetensors")
    # Minimal valid safetensors: 8-byte header length + empty JSON header
    header = b'{"__metadata__":{"format":"pt"}}'
    header_bytes = len(header).to_bytes(8, byteorder="little") + header
    with open(safetensors_path, "wb") as f:
        f.write(header_bytes)

    # Package into submission.zip
    zip_path = os.path.join(os.path.dirname(output_dir) or ".", "submission.zip")
    with zipfile.ZipFile(zip_path, "w", zipfile.ZIP_DEFLATED) as zf:
        zf.write(config_path, "adapter_config.json")
        zf.write(safetensors_path, "adapter_model.safetensors")

    print(f"Dry-run adapter created at {output_dir}/")
    print(f"Submission packaged at {zip_path}")
    return zip_path


def train(args):
    """Run the full training pipeline."""
    # Import heavy dependencies only when training
    try:
        import torch
        from datasets import Dataset
        from peft import LoraConfig, get_peft_model
        from transformers import AutoModelForCausalLM, AutoTokenizer, TrainingArguments
        from trl import SFTTrainer
    except ImportError as e:
        print(f"Missing dependency: {e}", file=sys.stderr)
        print("Install with: pip install torch transformers peft trl datasets", file=sys.stderr)
        sys.exit(1)

    # Load and format data
    print(f"Loading training data from {args.train_csv}")
    examples = load_train_csv(args.train_csv)
    print(f"Loaded {len(examples)} examples")

    # Load tokenizer first so format_chat_example can use apply_chat_template
    print(f"Loading tokenizer: {MODEL_NAME}")
    tokenizer = AutoTokenizer.from_pretrained(MODEL_NAME, trust_remote_code=True)
    if tokenizer.pad_token is None:
        tokenizer.pad_token = tokenizer.eos_token

    formatted = [{"text": format_chat_example(ex, tokenizer=tokenizer)} for ex in examples]
    dataset = Dataset.from_list(formatted)

    model = AutoModelForCausalLM.from_pretrained(
        MODEL_NAME,
        torch_dtype=torch.bfloat16,
        device_map="auto",
        trust_remote_code=True,
    )

    # Configure LoRA
    lora_config = LoraConfig(
        r=args.rank,
        lora_alpha=args.rank * 2,
        lora_dropout=0.05,
        target_modules=TARGET_MODULES,
        bias="none",
        task_type="CAUSAL_LM",
    )

    model = get_peft_model(model, lora_config)
    model.print_trainable_parameters()

    # Training arguments
    training_args = TrainingArguments(
        output_dir=args.output_dir,
        num_train_epochs=args.epochs,
        per_device_train_batch_size=args.batch_size,
        gradient_accumulation_steps=args.grad_accum,
        learning_rate=args.lr,
        warmup_ratio=0.03,
        weight_decay=0.01,
        bf16=True,
        gradient_checkpointing=True,
        logging_steps=10,
        save_strategy="epoch",
        save_total_limit=2,
        report_to="none",
        remove_unused_columns=False,
    )

    # Train
    trainer = SFTTrainer(
        model=model,
        args=training_args,
        train_dataset=dataset,
        processing_class=tokenizer,
        max_seq_length=args.max_seq_length,
    )

    print("Starting training...")
    trainer.train()

    # Save adapter
    print(f"Saving adapter to {args.output_dir}")
    model.save_pretrained(args.output_dir)
    tokenizer.save_pretrained(args.output_dir)

    # Package submission
    zip_path = os.path.join(os.path.dirname(args.output_dir) or ".", "submission.zip")
    adapter_config_path = os.path.join(args.output_dir, "adapter_config.json")
    safetensors_files = list(Path(args.output_dir).glob("*.safetensors"))

    if not safetensors_files:
        print("ERROR: No safetensors file found in output directory!", file=sys.stderr)
        sys.exit(1)

    with zipfile.ZipFile(zip_path, "w", zipfile.ZIP_DEFLATED) as zf:
        zf.write(adapter_config_path, "adapter_config.json")
        for sf in safetensors_files:
            zf.write(str(sf), sf.name)

    print(f"Submission packaged at {zip_path}")
    print("Run: python validate_submission.py submission.zip")


def main():
    parser = argparse.ArgumentParser(
        description="LoRA fine-tuning for NVIDIA Nemotron Model Reasoning Challenge"
    )
    parser.add_argument("--train-csv", default="train.csv",
                        help="Path to training CSV (id, prompt, answer)")
    parser.add_argument("--output-dir", default="./lora_output",
                        help="Directory to save the LoRA adapter")
    parser.add_argument("--rank", type=int, default=16,
                        help="LoRA rank (max 32)")
    parser.add_argument("--epochs", type=int, default=3)
    parser.add_argument("--lr", type=float, default=2e-5)
    parser.add_argument("--batch-size", type=int, default=4)
    parser.add_argument("--grad-accum", type=int, default=4)
    parser.add_argument("--max-seq-length", type=int, default=4096)
    parser.add_argument("--dry-run", action="store_true",
                        help="Create minimal adapter for validation testing (no GPU)")
    args = parser.parse_args()

    if args.rank > 32:
        print("ERROR: LoRA rank must be <= 32 (competition constraint)", file=sys.stderr)
        sys.exit(1)

    if args.dry_run:
        create_dry_run_adapter(args.output_dir, args.rank)
    else:
        train(args)


if __name__ == "__main__":
    main()
